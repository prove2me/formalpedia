-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TraceSpec.exists_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:08:46.338661+00:00
-- url     : https://prove2.me/submissions/d611479c-f144-4d06-a48f-11cedcd3407b

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_af.hex_e6.Thm_GlobalTheory_CompanionTheory_TraceSpec_trace_aeval_matrix
import Theorems.hex_aa.hex_26.Thm_GlobalTheory_CompanionTheory_TraceSpec_trace_aeval_gen
import Theorems.hex_ac.hex_cd.Thm_GlobalTheory_CompanionTheory_TraceSpec_trace_aeval_powMat_map
import Theorems.hex_13.hex_07.Thm_GlobalTheory_CompanionTheory_TraceSpec_charpoly_powMat
import Theorems.hex_d0.hex_5c.Thm_GlobalTheory_CompanionTheory_TraceSpec_isAlgebraic_of_root
import Theorems.hex_ca.hex_16.Thm_GlobalTheory_TraceAeval_charpoly_powMat
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_TraceAeval_powMat_map
import Theorems.hex_f9.hex_17.Thm_GlobalTheory_TraceAeval_trace_aeval_matrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceSpec
open GlobalTheory.TraceAeval (powMat powMat_map)
namespace GlobalTheory.CompanionTheory.TraceSpec
theorem _root_.solution {K L : Type} [Field K] [Field L] [CharZero K] [Algebra K L]
    [FiniteDimensional K L] (B₀ : Finset L) (x : L) :
    ∃ B' : Finset K, ∀ A' : Subring K, (↑B' : Set K) ⊆ A' →
      ∃ (A : Subring L) (hA : ∀ a : A', algebraMap K L a ∈ A) (_ : (↑B₀ : Set L) ⊆ A)
        (hx : x ∈ A) (ht : Algebra.trace K L x ∈ A'),
        ∀ (C : Type) [Field C] [IsAlgClosed C] (ev : A' →+* C), (∀ a, IsAlgebraic ℤ (ev a)) →
          ∃ (n : ℕ) (ev' : Fin n → (A →+* C)),
            (∀ j (a : A'), ev' j ⟨algebraMap K L a, hA a⟩ = ev a) ∧
            (∀ j a, IsAlgebraic ℤ (ev' j a)) ∧ ev ⟨_, ht⟩ = ∑ j, ev' j ⟨x, hx⟩ := by
  classical
  obtain ⟨pb⟩ : Nonempty (PowerBasis K L) := ⟨Field.powerBasisOfFiniteOfSeparable K L⟩
  have hint : IsIntegral K pb.gen := pb.isIntegral_gen
  choose P hP using fun b : L => pb.exists_eq_aeval' b
  refine ⟨(minpoly K pb.gen).coeffs ∪ (insert x B₀).biUnion fun b => (P b).coeffs,
    fun A' hB' => ?_⟩
  have hmc : (↑(minpoly K pb.gen).coeffs : Set K) ⊆ A' := fun c hc =>
    hB' (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hc)))
  have hPc : ∀ b ∈ insert x B₀, (↑(P b).coeffs : Set K) ⊆ A' := fun b hb c hc =>
    hB' (Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_coe.1 hc⟩)))
  let m' : A'[X] := (minpoly K pb.gen).toSubring A' hmc
  have hm'map : m'.map A'.subtype = minpoly K pb.gen := map_toSubring _ _ _
  have hm' : m'.Monic := (monic_toSubring _ _ _).2 (minpoly.monic hint)
  let Q : ∀ b ∈ insert x B₀, A'[X] := fun b hb => (P b).toSubring A' (hPc b hb)
  have hQ : ∀ b hb, (Q b hb).map A'.subtype = P b := fun b hb => map_toSubring _ _ _
  let f : A'[X] →+* L := eval₂RingHom ((algebraMap K L).comp A'.subtype) pb.gen
  have hf : ∀ p : A'[X], f p = aeval pb.gen (p.map A'.subtype) := fun p => by
    rw [aeval_def, eval₂_map]; rfl
  have hfQ : ∀ b hb, f (Q b hb) = b := fun b hb => by rw [hf, hQ b hb, ← hP b]
  have hdvd : ∀ p : A'[X], f p = 0 → m' ∣ p := by
    intro p hp
    rw [hf] at hp
    have h2 : minpoly K pb.gen ∣ p.map A'.subtype := minpoly.dvd K pb.gen hp
    have h3 : (p %ₘ m').map A'.subtype = 0 := by
      rw [map_modByMonic _ hm', hm'map]
      exact (modByMonic_eq_zero_iff_dvd (minpoly.monic hint)).2 h2
    have h4 : p %ₘ m' = 0 :=
      map_injective _ Subtype.val_injective (by rw [h3, Polynomial.map_zero])
    exact (modByMonic_eq_zero_iff_dvd hm').1 h4
  have hxm := Finset.mem_insert_self x B₀
  have hT : Algebra.trace K L x = ((aeval (powMat pb.dim m') (Q x hxm)).trace : A') := by
    have h := trace_aeval_powMat_map A'.subtype pb.dim hm' (Q x hxm)
    rw [hm'map, hQ x hxm, ← trace_aeval_gen pb, ← hP x] at h
    exact h
  have hTm : Algebra.trace K L x ∈ A' := hT ▸ Subtype.mem _
  have hAm : ∀ a : A', algebraMap K L a ∈ f.range := fun a =>
    ⟨Polynomial.C a, by simp [f]⟩
  have hxA : x ∈ f.range := ⟨Q x hxm, hfQ x hxm⟩
  refine ⟨f.range, hAm, fun b hb => ⟨Q b (Finset.mem_insert_of_mem hb), hfQ b (Finset.mem_insert_of_mem hb)⟩, hxA, hTm, ?_⟩
  intro C _ _ ev hev
  let ψ := m'.map ev
  have hψ : ψ.Monic := hm'.map ev
  have hnat : ψ.natDegree = pb.dim := by
    rw [hm'.natDegree_map ev, ← hm'.natDegree_map A'.subtype, hm'map, pb.natDegree_minpoly]
  have hker : ∀ ρ, ψ.eval ρ = 0 →
      ∃ e : f.range →+* C, ∀ p, e (f.rangeRestrict p) = eval₂ ev ρ p := by
    intro ρ hρ
    have hk : RingHom.ker f.rangeRestrict ≤ RingHom.ker (eval₂RingHom ev ρ) := by
      intro p hp
      have hp0 : f p = 0 := congrArg Subtype.val ((RingHom.mem_ker).1 hp)
      obtain ⟨q, rfl⟩ := hdvd p hp0
      rw [RingHom.mem_ker, coe_eval₂RingHom, eval₂_mul, ← eval_map, show m'.map ev = ψ from rfl,
        hρ, zero_mul]
    exact ⟨f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨_, hk⟩, fun p =>
      RingHom.liftOfRightInverse_comp_apply _ _ _ _ p⟩
  let l := ψ.roots.toList
  have hl : ∀ j : Fin l.length, ψ.eval (l.get j) = 0 := fun j => by
    have h : l.get j ∈ ψ.roots := Multiset.mem_toList.1 (List.get_mem _ _)
    exact (mem_roots hψ.ne_zero).1 h
  choose e he using fun j => hker (l.get j) (hl j)
  have hρ : ∀ j, IsAlgebraic ℤ (l.get j) := fun j =>
    isAlgebraic_of_root ψ hψ.ne_zero (fun i => by rw [coeff_map]; exact hev _) (hl j)
  refine ⟨l.length, e, ?_, ?_, ?_⟩
  · intro j a
    have h : (⟨algebraMap K L a, hAm a⟩ : f.range) = f.rangeRestrict (Polynomial.C a) :=
      Subtype.ext (by simp [f])
    rw [h, he, eval₂_C]
  · rintro j ⟨_, p, rfl⟩
    have h : (⟨f p, ⟨p, rfl⟩⟩ : f.range) = f.rangeRestrict p := rfl
    rw [h, he, eval₂_eq_sum_range]
    exact (Subalgebra.algebraicClosure ℤ C).sum_mem fun i _ =>
      mul_mem (hev _) (pow_mem (hρ j) _)
  · have h1 : (⟨Algebra.trace K L x, hTm⟩ : A') = (aeval (powMat pb.dim m') (Q x hxm)).trace :=
      Subtype.ext hT
    have h2 : (⟨x, hxA⟩ : f.range) = f.rangeRestrict (Q x hxm) := Subtype.ext (hfQ x hxm).symm
    rw [h1, ← trace_aeval_powMat_map ev pb.dim hm', trace_aeval_matrix,
      charpoly_powMat hψ _ hnat, h2]
    simp only [he, ← eval_map]
    change (ψ.roots.map fun z => eval z ((Q x hxm).map ev)).sum = _
    rw [← Multiset.coe_toList ψ.roots, Multiset.map_coe, Multiset.sum_coe]
    exact (Fin.sum_univ_fun_getElem l fun z => eval z ((Q x hxm).map ev)).symm
end GlobalTheory.CompanionTheory.TraceSpec
