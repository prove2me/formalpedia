-- Prove2me | solution 1 for GlobalTheory.TruncKer.RadInv.ratAct_inv_e_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:45:42.504659+00:00
-- url     : https://prove2.me/submissions/f9cb1bfb-4f1d-4e09-8ee9-a592b36e1e30

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_ab.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationFamilyUnipotentInvariant
import Theorems.hex_1c.hex_b8.Thm_GlobalTheory_TruncKer_RadInv_below_invSV
import Theorems.hex_d1.hex_7d.Thm_GlobalTheory_TruncKer_RadInv_below_single_stdVec
import Theorems.hex_a0.hex_39.Thm_GlobalTheory_TruncKer_RadInv_sub_mono
import Theorems.hex_be.hex_41.Thm_GlobalTheory_TruncKer_RadInv_sub_single_le
import Theorems.hex_56.hex_09.Thm_GlobalTheory_TruncKer_RadInv_exists_ne_zero_mem_sub
import Theorems.hex_01.hex_1a.Thm_GlobalTheory_TruncKer_RadInv_ratAct_inv_apply
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab unipRad IsIsotropic diagH)
open scoped NNReal TensorProduct
open GlobalTheory GlobalTheory.TruncKer GlobalTheory.TruncKer.RadInv
variable {D : D7} {V : HSp D}
namespace GlobalTheory.TruncKer.RadInv
theorem _root_.solution (Φ : WittFrame V) {π : Equiv.Perm (Fin (wittIndex V))} {ε : Fin (wittIndex V) → SignTypeˣ}
    {w : GF V} (hw : Φ.IsWeylRep D.sp.cm π ε w) {i j : Fin (wittIndex V)} (hij : i ≤ j) :
    ratAct D.sp.cm V w⁻¹ (Φ.e i) ∈ Φ.sub (invSV π ε (stdVec j)) := by
  obtain ⟨y, hy, hy0⟩ := exists_ne_zero_mem_sub Φ π ε i
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (sub_single_le Φ i (hw _ y hy))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hy0 (by rw [← ratAct_inv_apply w y, ← hc, map_zero])
  have e : Φ.e i = ratAct D.sp.cm V w (c⁻¹ • y) := by
    rw [map_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [e, ratAct_inv_apply]
  exact sub_mono Φ (below_invSV π ε (below_single_stdVec hij)) (Submodule.smul_mem _ _ hy)
end GlobalTheory.TruncKer.RadInv
