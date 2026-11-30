-- Prove2me | solution 1 for UpperTheory.V.Alg.M.admissibility_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:56:36.894151+00:00
-- url     : https://prove2.me/submissions/642ae7ae-56a8-483a-a519-a62a49db3058

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_fb.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ExistsSecNotMem
import Definitions.hex_74.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_SameDegreeZeroOfRestriction
import Definitions.hex_36.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_PrimeMaximalOrKernel
import Definitions.hex_c6.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_TspHolds
import Definitions.hex_e5.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_GrEqRange
import Definitions.hex_85.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_FgHolds
import Definitions.hex_1a.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_HomHolds
import Definitions.hex_7f.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_AdmissibilityHolds
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e2.hex_7e.Thm_UpperTheory_V_Alg_M_emb_holds
import Theorems.hex_a0.hex_9f.Thm_UpperTheory_V_Alg_M_fg_holds
import Theorems.hex_bd.hex_4c.Thm_UpperTheory_V_Alg_M_hom_holds
import Theorems.hex_d1.hex_fd.Thm_UpperTheory_V_Alg_M_mem_oz
import Theorems.hex_87.hex_46.Thm_UpperTheory_V_Alg_M_std_holds
import Theorems.hex_93.hex_d6.Thm_UpperTheory_V_Alg_M_tsp_holds
import Theorems.hex_1a.hex_9b.Thm_UpperTheory_V_Alg_M_zi_holds
import Theorems.hex_5c.hex_9c.Thm_UpperTheory_V_Alg_M_zii_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Alg.M.mem_oz


section
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
private theorem irr_fg {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    (𝒜 : Deg k → Submodule B R) (h : ∀ i, (𝒜 (e i)).FG) : (Irr 𝒜).FG := by
  unfold Irr
  refine Finset.prod_induction _ Ideal.FG (fun a b ha hb => Submodule.FG.mul ha hb) ?_ fun i _ => ?_
  · rw [Ideal.one_eq_top]; exact ⟨{1}, by simp⟩
  · obtain ⟨t, ht⟩ := h i
    refine ⟨t, ?_⟩
    rw [← ht]
    exact (Submodule.span_span_of_tower B R (t : Set R)).symm
private theorem mN_fg {O A : Type} [CommRing O] [CommRing A] [Algebra O A] (𝒜 : ℤ → Submodule O A)
    [GradedAlgebra 𝒜] (h : ∀ j, (oz 𝒜 j).FG) (F : A) : ∀ i, (mN 𝒜 F i).FG := by
  intro i
  fin_cases i
  · exact h (-2)
  · exact h 2
  · exact Submodule.FG.sup (Submodule.fg_span_singleton _) (((h (-2)).mul (h (-2))).mul (h 2))
end

set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
namespace UpperTheory.V.Alg.M
theorem _root_.solution :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
      (K : Type) [Field K] [Algebra O K] [IsAlgClosed K] [FaithfulSMul O K]
      (A : Type) [CommRing A] [Algebra O A] (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜] [IsCO O (𝒜 0)] (x : A →ₐ[O] O), IsWRing 𝒜 x →
    ∀ (r s r' s' m : ℕ) (Q : Eqns 𝒜 x r s r' s' m),
    SpansCot x 𝒜 (-1) Q.F → SpansCot x 𝒜 (-2) Q.G → M2 𝒜 Q.ideal → M3 𝒜 K x Q.ideal →
    ∀ a : 𝒜 0, M5 𝒜 K x Q.ideal a → ∀ J : Ideal (mR Q), (∀ i, algebraMap (𝒜 0) (mR Q) ⟨Q.Z i, (Q.hZ i).1⟩ ∈ J) →
      admitted (mGr Q) (ts Q ++ [(0, algebraMap (𝒜 0) (mR Q) a)]) J := by
  intro O _ _ _ _ _ K _ _ _ _ A _ _ 𝒜 _ _ x hW r s r' s' m Q hF hG h2 h3 a h5 J hJ
  have hstd : Std (mGr Q) := std_holds (𝒜 0) A 3 _ (mN_fg 𝒜 (fg_holds O A 𝒜 x hW) _)
  have hfg : ((maximalIdeal (𝒜 0)).map (algebraMap (𝒜 0) (mR Q)) * Irr (mGr Q)).FG :=
    Submodule.FG.mul (Ideal.FG.map (IsNoetherian.noetherian _) _) (irr_fg _ hstd.fg)
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ hfg
  rw [Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro p ⟨hle, hp⟩
  by_cases hirr : Irr (mGr Q) ≤ p
  · exact Ideal.mul_le_right.trans hirr
  refine Ideal.mul_le_left.trans ?_
  have hsec : secs (ts Q) ≤ p := by
    refine le_trans (Ideal.span_mono ?_) (le_sup_right.trans hle)
    rintro t ⟨d, hd⟩
    exact ⟨d, List.mem_append_left _ hd⟩
  have ha : algebraMap (𝒜 0) (mR Q) a ∈ p :=
    (le_sup_right.trans hle) (Ideal.subset_span ⟨0, List.mem_append_right _ (List.mem_singleton_self _)⟩)
  have hZ : ∀ i, algebraMap (𝒜 0) (mR Q) ⟨Q.Z i, (Q.hZ i).1⟩ ∈ p := fun i => hle (Ideal.mem_sup_left (hJ i))
  have hzi := (zi_holds O A 𝒜 x hW r s r' s' m Q p hp hirr hsec hZ).1
  have hP : (p.comap (algebraMap (𝒜 0) (mR Q))).IsPrime := Ideal.comap_isPrime _ _
  rcases emb_holds O K A 𝒜 x Q.ideal h2 _ hP hzi with h | ⟨_, σ, hσ⟩
  · rw [Ideal.map_le_iff_le_comap, h]
  refine zii_holds O K A 𝒜 x hW r s r' s' m Q hF hG h2 h3 p hp hirr hsec hZ ?_
  rw [Ideal.map_le_iff_le_comap, ← hσ, idD, Ideal.span_le]
  rintro b ⟨f, hf, g, hg, hb⟩
  by_contra hne
  obtain ⟨ξ, hξ, hres⟩ := tsp_holds O K A 𝒜 x hW Q.ideal (hom_holds O A 𝒜 x hW r s r' s' m Q).1 σ
    (fun b hb => by
      have : b ∈ RingHom.ker σ := by rw [hσ]; exact hzi b hb
      exact this)
  have hval : ∀ c : 𝒜 0, ξ c = σ c := fun c => by rw [← hres]; rfl
  have hfg0 : ξ f * ξ g ≠ 0 := by
    rw [← map_mul, ← hb, hval]
    exact hne
  refine h5.2.2 ξ hξ ⟨fun h => ?_, fun h => ?_⟩ ?_
  · exact left_ne_zero_of_mul hfg0 (h (-2) (by norm_num) f hf)
  · exact right_ne_zero_of_mul hfg0 (h 2 (by norm_num) g hg)
  · rw [hval]
    have : a ∈ RingHom.ker σ := by rw [hσ]; exact ha
    exact this
end UpperTheory.V.Alg.M
