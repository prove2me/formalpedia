-- Prove2me | solution 1 for Formalism.L2.Col.gco_mem_levLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:45:14.779883+00:00
-- url     : https://prove2.me/submissions/308f854f-69dc-4200-be05-d6fa4799e449

import Definitions.hex_64.hex_e6.Def_Formalism_LocalToGlobal_Columns_TiedGlLoc
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_d5.hex_75.Def_Formalism_LocalToGlobal_Columns_TiedGlCore
import Theorems.hex_23.hex_ba.Thm_Formalism_L2_Col_gco_red_map
import Theorems.hex_49.hex_0e.Thm_Formalism_L2_Col_mem_mirabolicLevel_iff_reduction
import Theorems.hex_4e.hex_50.Thm_Formalism_L2_Col_rll_locL_base
import Theorems.hex_9a.hex_47.Thm_Formalism_L2_Col_rll_put_mem_St
import Theorems.hex_dc.hex_f7.Thm_Formalism_L2_Col_rll_put_mem_UAd
import Theorems.hex_65.hex_dd.Thm_Formalism_L2_Col_rll_put_red
import Theorems.hex_a9.hex_f0.Thm_Formalism_L2_Col_rll_put_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.UG.P Formalism.L2.DIV
open Formalism.L2.Forms (kv redM)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
  (v : HeightOneSpectrum (𝓞 F)) (spl : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
  (halg : ∀ a : v.adicCompletion F, spl ((1 : E) ⊗ₜ[F] a) = (a, a))
  (w : Pl E) (hw : ∀ a ∈ w.asIdeal, gloRho v spl halg (oToS F E a) = 0)
variable (Hw : ∀ w : SG, Subgroup (GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)))
namespace Formalism.L2.Col
theorem _root_.solution (w : SG) (hw : ∀ a ∈ w.1.asIdeal, gloRho v spl halg (oToS F E a) = 0) (hov : IsOver v w.1)
    (huniq : ∀ w' : SG, IsOver v w'.1 → w' = w) (hT : v ∉ plUnder F ST)
    (x : GL (Fin n) (E ⊗[F] v.adicCompletion F)) (hx : x ∈ levelVL hc.sig (1 : Matrix (Fin n) (Fin n) E) v (baseLb E n ST)) :
    x ∈ levLoc hc n ST SG (Subgroup.pi Set.univ Hw) v ↔
      ∃ M ∈ Hw w, (M : Matrix (Fin n) (Fin n) (kP w.1)).map (gloE v spl halg w.1 hw) =
        redM F v ((bc (gloPhi v spl) x : GL (Fin n) (v.adicCompletion F)) : Matrix (Fin n) (Fin n) (v.adicCompletion F)) := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hJ, hred⟩ := (mem_levU hc n ST SG _).1 hk
    exact ⟨_, hred w (Set.mem_univ w), gco_red_map n v spl halg w.1 hw (congruence_subgroup_le_stabilizer hc n ST hJ)⟩
  · rintro ⟨M, hM, hMx⟩
    have hxU : x ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (v.adicCompletion F) := hx.1
    have hxS : x ∈ stabGL (Formalism.L2.Herm.locL v (stdLat E n)) := by
      rw [← rll_locL_base n ST v hT]; exact hx.2
    have hS := rll_put_mem_St n v hxS
    have hJ : rll_put n v x ∈ J0 hc n ST := by
      refine (mem_mirabolicLevel_iff_reduction hc n ST).2 ⟨rll_put_mem_UAd hc n v hxU, hS, fun P hP => ?_⟩
      rw [rll_put_red n v x hS P (fun h => hT ⟨P, hP, h⟩)]
      exact Subgroup.one_mem _
    refine ⟨rll_put n v x, (mem_levU hc n ST SG _).2 ⟨hJ, ?_⟩, rll_put_self n v x⟩
    intro w' _
    show redAt 1 w'.1 ⟨rll_put n v x, congruence_subgroup_le_stabilizer hc n ST hJ⟩ ∈ Hw w'
    by_cases hw' : IsOver v w'.1
    · obtain rfl := huniq w' hw'
      have h1 := gco_red_map n v spl halg w'.1 hw (congruence_subgroup_le_stabilizer hc n ST hJ)
      rw [rll_put_self, ← hMx] at h1
      have h2 : redAt 1 w'.1 ⟨rll_put n v x, congruence_subgroup_le_stabilizer hc n ST hJ⟩ = M := by
        apply Units.ext
        ext i j
        have := congrFun (congrFun h1 i) j
        rw [Matrix.map_apply, Matrix.map_apply] at this
        exact (gloE v spl halg w'.1 hw).injective this
      rw [h2]; exact hM
    · rw [rll_put_red n v x _ w'.1 hw']
      exact Subgroup.one_mem _
end Formalism.L2.Col
