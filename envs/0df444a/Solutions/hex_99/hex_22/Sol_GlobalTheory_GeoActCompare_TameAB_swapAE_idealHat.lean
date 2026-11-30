-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.TameAB.swapAE_idealHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:24:27.651132+00:00
-- url     : https://prove2.me/submissions/4ed875e5-810e-4144-9657-a45a41176921

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverse
import Theorems.hex_47.hex_a6.Thm_GlobalTheory_GeoActCompare_TameAB_swapAE_mem
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameAB
variable {D : D7}
namespace GlobalTheory.GeoActCompare.TameAB
theorem _root_.solution {I : Ideal (𝓞 D.host.E)} {z : Af D.host.F ⊗[D.host.F] D.host.E}
    (hz : z ∈ LevelLiftConditions.idealHat D I) :
    ∃ s ∈ Formalism.L2.DIV.idS D.host.F I, ((s : LatticeBasisLifts.OAf D) : EAf D) = swapAE D z := by
  induction hz using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨b, hb, y, hy, rfl⟩ := hw
    refine ⟨Formalism.L2.DIV.oToS D.host.F D.host.E b * ⟨_, swapAE_mem hy⟩,
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hb), ?_⟩
    rw [RingHom.map_mul]
    rfl
  | zero => exact ⟨0, zero_mem _, by rw [RingHom.map_zero]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, e⟩ := hx
    obtain ⟨t, ht, e'⟩ := hy
    exact ⟨s + t, add_mem hs ht, by rw [RingHom.map_add, ← e, ← e']; rfl⟩
  | neg x _ hx =>
    obtain ⟨s, hs, e⟩ := hx
    exact ⟨-s, neg_mem hs, by rw [RingHom.map_neg, ← e]; rfl⟩
end GlobalTheory.GeoActCompare.TameAB
