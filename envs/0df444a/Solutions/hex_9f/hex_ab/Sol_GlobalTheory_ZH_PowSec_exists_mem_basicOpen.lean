-- Prove2me | solution 1 for GlobalTheory.ZH.PowSec.exists_mem_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:03:01.30278+00:00
-- url     : https://prove2.me/submissions/714403db-667e-4d15-ab4a-6687cc6ba017

import Mathlib
import Definitions.hex_e8.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsUnitOfVal
import Definitions.hex_ee.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EndoLbIsoSymmetryHypothesisExtendNormalModel
import Definitions.hex_29.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemBaseSectionValueChart
import Theorems.hex_b2.hex_58.Thm_GlobalTheory_ZH_PowSec_exists_pt
import Theorems.hex_9b.hex_8c.Thm_GlobalTheory_ZH_PowSec_exists_ne
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PowSec
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} (Q : ZHPre ρ M U₀)
variable {K : Type} [Field K] {c : S.J → Ω} {a a' : Q.L.L.ι}
variable {Q} {x : Sp K ⟶ Q.G.left} {v v' : K}
namespace GlobalTheory.ZH.PowSec
theorem _root_.solution {P : Scheme.{0}} {O : LB P} {I : Type} {τ : I → O.Sec}
    (hτ : ⨆ i, nonzeroLocus (τ i) = ⊤) (y : P) {k : O.ι} (hk : y ∈ O.U k) : ∃ i, y ∈ P.basicOpen ((τ i).f k) := by
  obtain ⟨F, _, g, hg⟩ := exists_pt y
  have h1 : ⊤ ≤ g ⁻¹ᵁ O.U k := fun w _ => show g w ∈ O.U k from Set.mem_of_eq_of_mem (hg w) hk
  obtain ⟨i, hi⟩ := exists_ne hτ g h1
  exact ⟨i, Set.mem_of_eq_of_mem (hg (IsLocalRing.closedPoint F)).symm
    ((le_preimage_basicOpen_iff g h1 _).2 hi.isUnit trivial)⟩
end GlobalTheory.ZH.PowSec
