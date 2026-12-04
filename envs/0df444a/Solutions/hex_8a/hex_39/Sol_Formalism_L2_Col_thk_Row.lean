-- Prove2me | solution 1 for Formalism.L2.Col.thk_Row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:37.869758+00:00
-- url     : https://prove2.me/submissions/7d3b3fc6-a871-41e6-9aea-cbc71defa82a

import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Definitions.hex_96.hex_c7.Def_Formalism_LocalToGlobal_Columns_TiedHK
import Theorems.hex_5b.hex_a2.Thm_Formalism_L2_Col_thk_L_le_Sh
import Theorems.hex_7d.hex_c7.Thm_Formalism_L2_Col_thk_L_le_Ker
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_52.hex_79.Thm_Formalism_L2_Col_rll_Row_of_maps
import Theorems.hex_60.hex_eb.Thm_Formalism_L2_Col_rll_baseLb_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} (SG : Finset (Pl E)) (H : Subgroup (GLG E n SG)) {π : 𝓞 E}
  (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
namespace Formalism.L2.Col
theorem _root_.solution {g : GL (Fin n) Rv} (hL : g ∈ stabGL (Formalism.L2.Herm.locL v (baseLb E n ST)))
    (hK : ∀ y ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE)),
      (g : Matrix (Fin n) (Fin n) Rv) *ᵥ y - y ∈ Formalism.L2.Herm.locL v (rll_dLat n pE⁻¹)) : rowLocalCondition n π v g := by
  refine rll_Row_of_maps n v h ?_ ?_ ?_
  · rw [← rll_baseLb_eq n h]; exact fun z hz => (hL z).1 hz
  · intro z hz
    have := add_mem (thk_L_le_Sh n v h _ (hK z hz)) hz
    rwa [sub_add_cancel] at this
  · intro z hz
    exact thk_L_le_Ker n v h _ (hK z hz)
end Formalism.L2.Col
