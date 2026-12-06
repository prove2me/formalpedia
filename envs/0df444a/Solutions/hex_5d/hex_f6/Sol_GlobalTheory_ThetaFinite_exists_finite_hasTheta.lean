-- Prove2me | solution 1 for GlobalTheory.ThetaFinite.exists_finite_hasTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:33:19.581331+00:00
-- url     : https://prove2.me/submissions/e882994b-724b-413e-9ed7-e7cce887f838

import Mathlib
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Definitions.hex_34.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgClosedPrincipallyPolarizedHasThetaStatement
import Definitions.hex_68.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDescentFiniteExtension
import Definitions.hex_d6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyThetaAfterExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_27.hex_26.Thm_GlobalTheory_PPAS_exists_pull
import Theorems.hex_a6.hex_ac.Thm_GlobalTheory_SecPullIso_exists_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a1.hex_55.Thm_GlobalTheory_T_algClosed_principally_polarized_hasTheta
import Theorems.hex_f1.hex_c2.Thm_GlobalTheory_T_theta_descent_finite_extension
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_57.hex_40.Thm_GlobalTheory_VeryAmplePow_exists_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open GlobalTheory GlobalTheory.ThetaFinite
namespace GlobalTheory.ThetaFinite
theorem _root_.solution : ∀ (K : Type) [Field K] (P : PPAS (Sp K)), ∃ (F : Type) (_ : Field F) (_ : Algebra K F), FiniteDimensional K F ∧ ∃ (Q : PPAS (Sp F)) (ψ : Q.A.left ⟶ P.A.left), Q.IsPull P (Spec.map (CommRingCat.ofHom (algebraMap K F))) ψ ∧ Q.HasTheta := by
  intro K _ P
  obtain ⟨PΩ, ψ, -, h⟩ := PPAS.exists_pull (Sp K) (Sp (AlgebraicClosure K)) P
    (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
  exact GlobalTheory.T.theta_descent_finite_extension K P (AlgebraicClosure K) PΩ ψ h (GlobalTheory.T.algClosed_principally_polarized_hasTheta _ PΩ)
end GlobalTheory.ThetaFinite
