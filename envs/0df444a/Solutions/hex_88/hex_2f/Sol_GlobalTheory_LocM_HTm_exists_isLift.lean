-- Prove2me | solution 1 for GlobalTheory.LocM.HTm.exists_isLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:06:08.073644+00:00
-- url     : https://prove2.me/submissions/defd7d52-fb06-4de6-8d79-208142b65e0b

import Mathlib
import Definitions.hex_45.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FibLatPreSubSpanSubLe
import Definitions.hex_0e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelLabelExtendsOfOrthogonalToExtended
import Definitions.hex_cf.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsQuasicoherentDualOm
import Theorems.hex_c9.hex_26.Thm_GlobalTheory_LocM_HTm_mem_imHT
import Theorems.hex_51.hex_0d.Thm_GlobalTheory_LocM_HTm_mem_omP_iff
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_27.hex_cc.Thm_P2M_GlobalTheory_KernelNoTorsion_torsionLift___104fe53c2c33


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.ShFam
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC freeModule freeBasis sectionsHom)
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.HTSheaf
open GlobalTheory.KernelNoTorsion (torsionLift torsionLift_ι)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.HTm
open EigenSplit (IsSplitting eigenSub baseChangeAction tensorAction)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable (Dw : Datum H)
variable {Dw} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  (Z : Mdl Y i₀)
variable {Z} {n : ℕ} (h : HTOn Z n)
namespace GlobalTheory.LocM.HTm
theorem _root_.solution (t : Dw.La) {U : Z.X.Opens} (hU : IsAffineOpen U) : ∃ s : Γ((omP h).toMod, U), IsLift h t s :=
  have ⟨s, hs⟩ := QCoh.surjective_cokernel_π_app (p ^ n • 𝟙 Z.om) hU (resM _ le_top (h.1 t))
  ⟨(omP h).mkSec s ((mem_omP_iff h).2 (hs ▸ (imHT h).res_mem le_top (mem_imHT h t))), hs⟩
end GlobalTheory.LocM.HTm
