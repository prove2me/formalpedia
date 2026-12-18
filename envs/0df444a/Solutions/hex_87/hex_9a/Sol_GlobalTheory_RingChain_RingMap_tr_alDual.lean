-- Prove2me | solution 1 for GlobalTheory.RingChain.RingMap.tr_alDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:03:17.044692+00:00
-- url     : https://prove2.me/submissions/dcf38389-1b23-4a93-a5c5-17c4199894ea

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaPhiInv
import Definitions.hex_73.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainMap
import Theorems.hex_f5.hex_6b.Thm_GlobalTheory_RingChain_RingMap_b_eq_tr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_64.hex_59.Thm_GlobalTheory_KS_InvHom_inv_mul
import Theorems.hex_87.hex_26.Thm_GlobalTheory_PerfdLat_PrismData_toLie_surjective
import Theorems.hex_a8.hex_5b.Thm_GlobalTheory_PerfdLat_b_eq_unit_smul_alDual
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_8f.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticOffDiagonalBounds_coord
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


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
open CategoryTheory WittVector
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.RingMap
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S S' : CycPerfd p} {h : ℕ}
variable [Algebra S.R S'.R] {α : Ainf p S.R →+* Ainf p S'.R} {G : PDivGroup p S.R} {G' : PDivGroup p S'.R}
  {c : ConstTate (eps S) G} {c' : ConstTate (eps S') G'} {e : G.height = h} {e' : G'.height = h}
  {M : Matrix (Fin h) (Fin h) ℤ}
variable {D}
namespace GlobalTheory.RingChain.RingMap
theorem _root_.solution (hα : S.Over S' α) (hT : ∀ m, ∃ m', coord D c' m' = tr e e' M α (coord D c m)) (y : G.Lie) :
    ∃ y', c'.alDual y' = tr e e' M (algebraMap S.R S'.R) (c.alDual y) := by
  obtain ⟨u, hu⟩ := b_eq_unit_smul_alDual p D S
  obtain ⟨u', hu'⟩ := b_eq_unit_smul_alDual p D S'
  obtain ⟨m, rfl⟩ := D.toLie_surjective G y
  obtain ⟨m', hm⟩ := hT m
  refine ⟨algebraMap S.R S'.R (u⁻¹ : S.Rˣ) • (u' : S'.R) • D.toLie G' m', ?_⟩
  rw [map_smul, map_smul, ← (hu' G' c').1, b_eq_tr hα hm, ← map_smulₛₗ, (hu G c).1, smul_smul, Units.inv_mul, one_smul]
end GlobalTheory.RingChain.RingMap
