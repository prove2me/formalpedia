-- Prove2me | solution 1 for UpperTheory.V.Fr.c1ch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:29:02.715555+00:00
-- url     : https://prove2.me/submissions/157a9669-dffd-4a44-97c7-59827a41896d

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_68.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_ClChain
import Definitions.hex_26.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_ClComp
import Definitions.hex_ec.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EnnrealVolumeRatioStepCancel
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_f1.hex_1f.Thm_UpperTheory_V_AlgebraTools_Conn_clChain
import Theorems.hex_5a.hex_1b.Thm_UpperTheory_V_AlgebraTools_Conn_clComp
import Theorems.hex_45.hex_f8.Thm_UpperTheory_V_CA_IsCL_of_isCO
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
private theorem ennreal_volume_ratio_step_cancel (a h : ℕ) (x : WithBot ℕ∞) (H : ((a + h : ℕ) : WithBot ℕ∞) ≤ x + h) :
    (a : WithBot ℕ∞) ≤ x := by
  induction x using WithBot.recBotCoe with
  | bot =>
    exfalso
    have h1 : ((a + h : ℕ) : WithBot ℕ∞) ≤ ⊥ := by simpa using H
    exact absurd h1 (by simp)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      have h2 : ((a + h : ℕ) : WithBot ℕ∞) ≤ ((n + h : ℕ) : WithBot ℕ∞) := by
        simpa using H
      have h3 : a + h ≤ n + h := by exact_mod_cast h2
      have h4 : a ≤ n := by omega
      exact_mod_cast h4
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] (h D : ℕ) (f : Fin h → R), (nilradical R).IsPrime → (∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : IsAdicComplete (maximalIdeal O) O) (_ : Algebra O R), IsCO O R) → (∀ i, f i ∈ maximalIdeal R) → ((D + 1 + h : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R → Chained (Ideal.span (Set.range f)) D := by
  intro R _ _ _ _ h D f hnil hO hf hdim
  obtain ⟨O, _, _, _, _, _, hCO⟩ := hO
  haveI : IrreducibleSpace (PrimeSpectrum R) :=
    (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical).2 hnil
  have hCL : UpperTheory.V.CA.IsCL O R := UpperTheory.V.CA.IsCL.of_isCO O R
  set a : Ideal R := Ideal.span (Set.range f) with ha_def
  have hara : ReciprocityTheory.CA.AraLE a h := by
    classical
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · exact (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin])
    · rw [ha_def, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hne : a ≠ ⊤ := by
    intro htop
    have hle : a ≤ maximalIdeal R := by
      rw [ha_def, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hf i
    exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (htop ▸ hle))
  refine ⟨fun P hP => ?_, fun P hP Q hQ => ?_⟩
  · have hc := UpperTheory.V.AlgebraTools.Conn.clComp hCL a P h hara hP
    exact ennreal_volume_ratio_step_cancel (D + 1) h _ (hdim.trans hc)
  · have hdim' : ((D + h + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := by
      have he : D + h + 1 = D + 1 + h := by omega
      rw [he]
      exact hdim
    exact UpperTheory.V.AlgebraTools.Conn.clChain hCL a h D hne hara hdim' P hP Q hQ
end UpperTheory.V.Fr
