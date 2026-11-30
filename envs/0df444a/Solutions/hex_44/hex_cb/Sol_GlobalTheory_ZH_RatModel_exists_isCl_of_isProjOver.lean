-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.exists_isCl_of_isProjOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:32:05.266803+00:00
-- url     : https://prove2.me/submissions/12d56b91-a481-414d-a255-793f75f20132

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveClosureIsProjOver
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveLatticeTwistGenerated
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_a9.hex_2f.Thm_GlobalTheory_TuplePoint_eq_point
import Theorems.hex_72.hex_78.Thm_GlobalTheory_ZH_RatModel_isCl_of_isClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
namespace GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry in
open scoped CategoryTheory.Obj in
attribute [local instance] Over.cartesianMonoidalCategory in
open Classical in
attribute [local instance] MvPolynomial.gradedAlgebra in
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : _root_.GlobalTheory.ZH.RatModel o Ω} in
private lemma valR_one_degeneration {L : Type} [Field L] {X : Scheme} (x : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp L ⟶ X)
    (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.valR x U 1 = 1 := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.valR
  rw [dif_pos h, map_one, map_one]
variable {J : Type} [Fintype J] [DecidableEq J]
end GlobalTheory.ZH.RatModel
end
end

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
attribute [local instance] MvPolynomial.gradedAlgebra
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : _root_.GlobalTheory.ZH.RatModel o Ω}
namespace GlobalTheory.ZH.RatModel
namespace _root_.GlobalTheory.ZH.RatModel
theorem _root_.solution (h : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsProjOver M.s) :
    ∃ (n : ℕ) (t : Fin (n + 1) → Ω), M.IsCl t := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsProjOver at h
  obtain ⟨N, π, hπ, hcomm⟩ := h
  haveI := hπ
  have hx : (M.pt ≫ π) ≫ _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.PSpace.str o N = _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap (algebraMap o Ω) := by
    rw [Category.assoc, hcomm, M.pt_s]
  have hsub : ∀ p q : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp Ω, p = q := by
    intro p q
    exact Subsingleton.elim p q
  obtain ⟨p⟩ : Nonempty (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp Ω) := inferInstance
  obtain ⟨k, hk⟩ := _root_.GlobalTheory.ProjSpace.exists_mem_chart o N ((M.pt ≫ π) p)
  have htop : ⊤ ≤ (M.pt ≫ π) ⁻¹ᵁ _root_.GlobalTheory.ProjSpace.chart o N k := by
    intro q _
    rw [hsub q p]
    exact hk
  set t : Fin (N + 1) → Ω := fun j =>
    _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.valR (M.pt ≫ π) (_root_.GlobalTheory.ProjSpace.chart o N k) (_root_.GlobalTheory.ProjSpace.ratio o N k j) with ht_def
  have htk : t k = 1 := by
    simp only [ht_def]
    have : _root_.GlobalTheory.ProjSpace.ratio o N k k = 1 := by
      unfold _root_.GlobalTheory.ProjSpace.ratio
      exact _root_.GlobalTheory.ProjSpace.ratioOn_self
    rw [this]
    exact valR_one_degeneration _ _ htop
  have ht : t ≠ 0 := by
    intro h0
    have := congrFun h0 k
    rw [htk] at this
    exact one_ne_zero this
  have heq : M.pt ≫ π = _root_.GlobalTheory.TuplePoint.point o t ht :=
    _root_.GlobalTheory.TuplePoint.eq_point hx (i := k) (by rw [htk]; exact one_ne_zero)
      htop (fun j => by rw [htk, div_one])
  exact ⟨N, t, M.isCl_of_isClosedImmersion π heq⟩
end _root_.GlobalTheory.ZH.RatModel
end GlobalTheory.ZH.RatModel
