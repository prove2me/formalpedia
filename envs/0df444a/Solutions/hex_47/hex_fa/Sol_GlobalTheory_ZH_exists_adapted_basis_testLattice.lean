-- Prove2me | solution 1 for GlobalTheory.ZH.exists_adapted_basis_testLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:33:41.759136+00:00
-- url     : https://prove2.me/submissions/84fb9057-3766-4f5c-b231-2be927ccd5a7

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Theorems.hex_4d.hex_19.Thm_GlobalTheory_ZH_TestBasis_q_le_of_wt_eq
import Theorems.hex_6e.hex_b4.Thm_GlobalTheory_ZH_TestBasis_exists_norm_eq_exp
import Theorems.hex_6a.hex_84.Thm_GlobalTheory_ZH_TestBasis_exists_proj_ne_zero
import Theorems.hex_cd.hex_86.Thm_GlobalTheory_ZH_FreeNear_finite_char
import Theorems.hex_c9.hex_75.Thm_GlobalTheory_ZH_FreeNear_proj_orthogonal
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_24.hex_72.Thm_GlobalTheory_ZH_exists_basis_adapted_to_idempotents
import Theorems.hex_06.hex_f8.Thm_GlobalTheory_ZH_mem_OO_iff
import Theorems.hex_97.hex_36.Thm_GlobalTheory_ZH_not_isUnit_OO_iff
import Theorems.hex_27.hex_18.Thm_GlobalTheory_ZH_test_weights
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH
open FreeNear TestBasis
namespace GlobalTheory.ZH
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (τ : S.Test p y₀), (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) → ∃ (B : Matrix S.J S.J (PadicAlgCl p)) (l : S.J → PadicAlgCl p) (α : S.J → τ.X), (∀ i j, ‖B i j‖ ≤ 1) ∧ ‖B.det‖ = 1 ∧ (∀ i v₀, τ.q (α i) ≤ τ.q (α i + S.N • v₀)) ∧ (∀ i, ‖l i‖ = Real.exp (τ.q (α i) / S.N)) ∧ (∀ c, ∃ i, τ.wt (α i) = c) ∧ (∀ i, ((S.proj _ (τ.wt (α i))).map fun a => y₀ (algebraMap o S.R a)).mulVec (B i) = B i) ∧ τ.E = Submodule.span (OO p) (Set.range fun i j => l i * B i j) := by
  intro o Ω _ _ _ hA S p _ y₀ τ hint
  have : IsDomain o := hA.inj.isDomain
  have := finite_char S (S.perp τ.yy.ker)
  have := Fintype.ofFinite (S.perp τ.yy.ker →+ ZMod S.N)
  obtain ⟨hmul, hsum⟩ := proj_orthogonal S _ τ.isoFree
  let φ : o →+* OO p := (y₀.comp (algebraMap o S.R)).codRestrict (OO p) fun a => (mem_OO_iff _).2 (hint a)
  obtain ⟨κ, col, hdet, hspan⟩ := exists_basis_adapted_to_idempotents (OO p) S.J
    (S.perp τ.yy.ker →+ ZMod S.N) (fun c => φ.mapMatrix (S.proj _ c))
    (fun c c' => by
      rw [← map_mul, hmul]
      split_ifs <;> simp)
    (by rw [← map_sum, hsum, map_one])
  choose a ha hwa using (test_weights o Ω S p y₀ τ).1
  choose f hf using fun c => exists_norm_eq_exp τ (ha c)
  refine ⟨Matrix.of fun i j => y₀ (algebraMap o S.R (S.proj _ (κ i) j (col i))), fun i => f (κ i),
    fun i => a (κ i), fun i j => hint _, ?_, fun i => ha _, fun i => hf _, fun c => ?_, fun i => ?_, ?_⟩
  · have h1 : (((Matrix.of fun i j => φ.mapMatrix (S.proj _ (κ i)) j (col i)).det : OO p) : PadicAlgCl p) =
        (Matrix.of fun i j => y₀ (algebraMap o S.R (S.proj _ (κ i) j (col i)))).det :=
      RingHom.map_det (OO p).subtype _
    rw [← h1]
    exact le_antisymm ((mem_OO_iff _).1 (Subtype.prop _))
      (not_lt.1 fun h => (not_isUnit_OO_iff _).2 h hdet)
  · by_contra! h
    obtain ⟨j, i, hji⟩ := exists_proj_ne_zero τ (ha c)
    rw [hwa] at hji
    have h1 := (hspan c).le (Submodule.subset_span ⟨i, rfl⟩)
    have h2 : {v : S.J → OO p | ∃ i, κ i = c ∧ v = fun j => φ.mapMatrix (S.proj _ c) j (col i)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨i, hi, _⟩ => h i ((hwa _).trans hi)
    rw [h2, Submodule.span_empty, Submodule.mem_bot] at h1
    exact hji (congrArg Subtype.val (congrFun h1 j))
  · rw [hwa]
    funext j
    have h1 := congrArg (fun a => y₀ (algebraMap o S.R a)) (congrFun (congrFun (hmul (κ i) (κ i)) j) (col i))
    simp only [if_true, Matrix.mul_apply, map_sum, map_mul] at h1
    exact h1
  · refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨α, l, i, hα, hl, rfl⟩
      generalize hc : τ.wt α = c
      have h1 : ∀ w ∈ Submodule.span (OO p) {v : S.J → OO p | ∃ i, κ i = c ∧
          v = fun j => φ.mapMatrix (S.proj _ c) j (col i)},
          (fun j => f c * (w j : PadicAlgCl p)) ∈ Submodule.span (OO p) (Set.range fun i j =>
            f (κ i) * y₀ (algebraMap o S.R (S.proj _ (κ i) j (col i)))) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem _ h' =>
          obtain ⟨i', rfl, rfl⟩ := h'
          exact Submodule.subset_span ⟨i', rfl⟩
        | zero =>
          have : (fun j => f c * (((0 : S.J → OO p) j : OO p) : PadicAlgCl p)) = 0 := funext fun j => by simp
          rw [this]
          exact Submodule.zero_mem _
        | add a a' _ _ ha ha' =>
          convert Submodule.add_mem _ ha ha' using 1
          funext j
          simp [mul_add]
        | smul s a _ ha =>
          convert Submodule.smul_mem _ s ha using 1
          funext j
          change f c * ((s : PadicAlgCl p) * a j) = (s : PadicAlgCl p) * (f c * a j)
          ring
      have h2 := h1 _ ((hspan c).le (Submodule.subset_span ⟨i, rfl⟩))
      have hpos : 0 < ‖f c‖ := hf c ▸ Real.exp_pos _
      have h0 : f c ≠ 0 := norm_pos_iff.1 hpos
      have hq : l / f c ∈ OO p := by
        rw [mem_OO_iff, norm_div, div_le_one hpos, hf]
        refine hl.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)))
        exact q_le_of_wt_eq τ hα ((hwa c).trans hc.symm)
      have h3 : (fun j => l * y₀ (algebraMap o S.R (S.proj _ c j i))) =
          (⟨_, hq⟩ : OO p) • fun j => f c * y₀ (algebraMap o S.R (S.proj _ c j i)) := by
        funext j
        change _ = l / f c * (f c * y₀ (algebraMap o S.R (S.proj _ c j i)))
        rw [← _root_.mul_assoc, div_mul_cancel₀ _ h0]
      rw [h3]
      exact Submodule.smul_mem _ _ h2
    · rintro _ ⟨i, rfl⟩
      exact ⟨a (κ i), f (κ i), col i, ha _, (hf _).le, by rw [hwa]; rfl⟩
end GlobalTheory.ZH
