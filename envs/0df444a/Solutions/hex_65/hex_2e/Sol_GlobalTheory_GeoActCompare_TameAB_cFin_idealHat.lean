-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.TameAB.cFin_idealHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:37:25.216776+00:00
-- url     : https://prove2.me/submissions/85562c95-e157-428b-90e3-236728da5778

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverse
import Theorems.hex_95.hex_29.Thm_GlobalTheory_GeoActCompare_TameAB_cFin_tmul
import Theorems.hex_a0.hex_fe.Thm_GlobalTheory_GeoActCompare_TameAB_cFin_mem_intAE
import Theorems.hex_15.hex_81.Thm_GlobalTheory_GeoActCompare_TameAB_bar_bar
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
theorem _root_.solution (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) {I : Ideal (𝓞 D.host.E)}
    {z : Af D.host.F ⊗[D.host.F] D.host.E}
    (hz : z ∈ LevelLiftConditions.idealHat D (I.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E))) :
    cFin D z ∈ LevelLiftConditions.idealHat D I := by
  induction hz using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨b, hb, y, hy, rfl⟩ := hw
    obtain ⟨c, hc, rfl⟩ := (Ideal.mem_map_iff_of_surjective (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E)
      H.bar.surjective).1 hb
    refine AddSubgroup.subset_closure ⟨c, hc, _, cFin_mem_intAE H hy, ?_⟩
    rw [RingHom.map_mul, cFin_tmul, ← H.bar_eq]
    exact congrArg (fun t : 𝓞 D.host.E => ((1 : Af D.host.F) ⊗ₜ[D.host.F] (t : D.host.E)) * cFin D y) (bar_bar H c)
  | zero => rw [RingHom.map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [RingHom.map_add]; exact add_mem hx hy
  | neg x _ hx => rw [RingHom.map_neg]; exact neg_mem hx
end GlobalTheory.GeoActCompare.TameAB
