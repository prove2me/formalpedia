-- Prove2me | solution 1 for GlobalTheory.ValSchur.nfAll_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T11:18:36.545951+00:00
-- url     : https://prove2.me/submissions/f3ff11a8-710f-4343-a888-f08080e4a914

import Mathlib
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_8a.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValCPf
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_80.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RieszEigenvectorSesquilinearFunctionSpace
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_59.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitOfUnitary
import Theorems.hex_37.hex_5c.Thm_GlobalTheory_ValSchur_fockF_swap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.Forms Matrix MeasureTheory MvPolynomial
open Formalism.REAL (fockF)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ValSchur
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.ValSchur
theorem _root_.solution (lam : ι → DomWeight n) (p q : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    nfAll lam p q = star (nfAll lam q p) := by
  unfold nfAll
  rw [star_div₀, star_prod, ← fockF_swap]
  congr 1
  exact Finset.prod_congr rfl fun τ _ => fockF_swap _ _
end GlobalTheory.ValSchur
