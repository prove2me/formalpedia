-- Prove2me | solution 1 for GlobalTheory.SiegTh.PullO1.exists_unit_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:31:37.487649+00:00
-- url     : https://prove2.me/submissions/23cd98b3-e3d5-40bd-9a4b-99d6533ca615

import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullO1SectionCoordinatesPower
import Theorems.hex_de.hex_54.Thm_GlobalTheory_SiegTh_PullO1_valF_pt_mul
import Theorems.hex_50.hex_fb.Thm_GlobalTheory_SiegTh_PullO1_valF_pt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Points GlobalTheory.ZM
open GlobalTheory GlobalTheory.SiegTh GlobalTheory.SiegTh.PullO1
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.SiegTh.PullO1
theorem _root_.solution (M : RatModel o Ω) {V : M.Z.Opens} (hV : (V : Set M.Z).Nonempty) {w : Ω} (h0 : w ≠ 0)
    (h : ∀ z ∈ V, w ∈ M.O z ∧ w⁻¹ ∈ M.O z) : ∃ u : Γ(M.Z, V)ˣ, valF M.pt V (u : Γ(M.Z, V)) = w := by
  obtain ⟨f, hf⟩ := (RatModel.mem_ringOn_iff_exists hV).1 (RatModel.mem_ringOn.2 fun z hz => (h z hz).1)
  obtain ⟨g, hg⟩ := (RatModel.mem_ringOn_iff_exists hV).1 (RatModel.mem_ringOn.2 fun z hz => (h z hz).2)
  have hfg : f * g = 1 := M.valF_injective hV (by rw [valF_pt_mul M hV, valF_pt_one M hV, hf, hg, mul_inv_cancel₀ h0])
  exact ⟨⟨f, g, hfg, by rw [mul_comm]; exact hfg⟩, hf⟩
end GlobalTheory.SiegTh.PullO1
