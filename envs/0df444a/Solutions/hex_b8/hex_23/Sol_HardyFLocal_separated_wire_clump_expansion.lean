-- Prove2me | solution 1 for HardyFLocal.separated_wire_clump_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:47:28.114026+00:00
-- url     : https://prove2.me/submissions/412354a2-c372-48d0-ab01-ee236d69eb55

import Definitions.hex_0e.hex_fb.Def_HardyFLocal_ClumpCausaloid
import Theorems.hex_fe.hex_d5.Thm_HardyFLocal_eq24_general_chain
open HardyFLocal
namespace WireExpansion
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private noncomputable def pass {r : ℕ} (g f : Fin r → Op (Fin 2)) : List (Fin r) → Op (Fin 2)
  | [] => LinearMap.id
  | i :: is => ((pass g f is).comp (g i)).comp (f i)
private theorem run_pass {r : ℕ} (g f : Fin r → Op (Fin 2)) (is : List (Fin r)) (a : Mat) :
    pass g f is a = is.foldl (fun b i => g i (f i b)) a := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih => exact ih _
private theorem pass_congr {r : ℕ} (g f h : Fin r → Op (Fin 2)) (is : List (Fin r))
    (eq : ∀ i ∈ is, f i = h i) : pass g f is = pass g h is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [pass,eq i (by simp),ih (fun j hj => eq j (by simp [hj]))]
private noncomputable def wire {r : ℕ} (a : Mat) (g : Fin r → Op (Fin 2)) :
    MultilinearMap ℝ (fun _ : Fin r => Op (Fin 2)) ℂ := by
  classical
  let obs (f : Fin r → Op (Fin 2)) := (pass g f (List.finRange r) a).trace
  have slot (f : Fin r → Op (Fin 2)) (i : Fin r) :
      ∃ F : Op (Fin 2) →ₗ[ℝ] ℂ, ∀ Φ, obs (Function.update f i Φ) = F Φ := by
    obtain ⟨pre,post,sp⟩ := List.mem_iff_append.mp (List.mem_finRange i)
    have nd := List.nodup_finRange r
    rw [sp,List.nodup_append,List.nodup_cons] at nd
    let before := pass g f pre a
    let applyAt : Op (Fin 2) →ₗ[ℝ] Mat :=
      { toFun := fun Φ => Φ before, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    refine ⟨(Matrix.traceLinearMap _ ℝ ℂ).comp
      ((((pass g f post).comp (g i)).restrictScalars ℝ).comp applyAt),?_⟩
    intro Φ
    let u := Function.update f i Φ
    have hp : pass g u pre = pass g f pre := pass_congr _ _ _ _ (fun j hj =>
      Function.update_of_ne (nd.2.2 j hj i (by simp)) _ _)
    have hs : pass g u post = pass g f post := pass_congr _ _ _ _ (fun j hj =>
      Function.update_of_ne (fun (h : j = i) => nd.2.1.1 (h ▸ hj)) _ _)
    change (pass g u (List.finRange r) a).trace = _
    rw [sp,run_pass,List.foldl_append,List.foldl_cons,← run_pass,← run_pass,hs,hp]
    simp [u,applyAt,before]
  refine MultilinearMap.mk' obs ?_ ?_
  · intro f i x y; obtain ⟨F,h⟩ := slot f i; simp only [h,map_add]
  · intro f i c x; obtain ⟨F,h⟩ := slot f i; simp only [h,map_smul]

private theorem one_wire {r : ℕ} (S : FiducialFamily) (a : Mat)
    (g : Fin r → Op (Fin 2)) (ls : Fin r → List Ω) :
    let tr := fun f : Fin r → Op (Fin 2) => ((List.finRange r).foldl (fun b i => g i (f i b)) a).trace
    tr (fun i => compose S (ls i)) =
      ∑ k : Fin r → Ω, (∏ i, chainConst (pairTable S) (ls i) (k i)) • tr (fun i => S.map (k i)) := by
  classical
  let F := wire a g
  have ev (f : Fin r → Op (Fin 2)) : F f = ((List.finRange r).foldl (fun b i => g i (f i b)) a).trace :=
    congrArg Matrix.trace (run_pass g f _ a)
  dsimp only
  simp only [← ev]
  have e : (fun i => compose S (ls i)) = fun i => ∑ j, chainConst (pairTable S) (ls i) j • S.map j :=
    funext (fun i => ((eq24_general_chain S).2 (ls i)).1)
  rw [e,F.map_sum]
  exact Finset.sum_congr rfl (fun k _ => F.map_smul_univ _ _)
end WireExpansion

open WireExpansion
theorem solution {W : Type} [Fintype W] [DecidableEq W] (r : W → ℕ) (S : FiducialFamily)
    (A : W → Matrix (Fin 2) (Fin 2) ℂ) (gap : ∀ q, Fin (r q) → Op (Fin 2))
    (ls : ∀ q, Fin (r q) → List Ω) :
    let tr := fun q (f : Fin (r q) → Op (Fin 2)) =>
      ((List.finRange (r q)).foldl (fun b i => gap q i (f i b)) (A q)).trace
    (∏ q, tr q (fun i => compose S (ls q i))) =
      ∑ k : (∀ q, Fin (r q) → Ω), (∏ q, ∏ i, chainConst (pairTable S) (ls q i) (k q i)) •
        ∏ q, tr q (fun i => S.map (k q i)) := by
  classical
  dsimp only
  simp_rw [one_wire S]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Complex.real_smul,Finset.prod_mul_distrib,Complex.ofReal_prod]
