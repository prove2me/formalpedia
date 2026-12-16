-- Prove2me | solution 1 for GlobalTheory.UPoinc.LocSpread.exists_mul_eq_of_mem_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:58:50.794075+00:00
-- url     : https://prove2.me/submissions/f2584797-fe60-4d86-9026-a73c21e978b7

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitIntCastStalkIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_13.hex_95.Thm_GlobalTheory_AmpleSpread_exists_basicOpen_le
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_58.hex_35.Thm_GlobalTheory_SheafLES_res_apply
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.LocSpread
set_option backward.isDefEq.respectTransparency false
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {w : M.Z}
namespace GlobalTheory.UPoinc.LocSpread
theorem _root_.solution {V : M.Z.Opens} (hV : IsAffineOpen V) (hwV : w ∈ V) {x : Ω} (hx : x ∈ M.O w) :
    ∃ a ∈ M.ringOn V, ∃ b ∈ M.ringOn V, b ≠ 0 ∧ b⁻¹ ∈ M.O w ∧ x * b = a := by
  obtain ⟨U, f, hwU, rfl⟩ := hx
  have hne : (V : Set M.Z).Nonempty := ⟨w, hwV⟩
  obtain ⟨g, hgU, hwg⟩ := hV.exists_basicOpen_le (V := U) ⟨w, hwU⟩ hwV
  have hg : ((M.Z.basicOpen g : M.Z.Opens) : Set M.Z).Nonempty := ⟨w, hwg⟩
  have := hV.isLocalization_basicOpen g
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g (resG M.Z hgU f)
  have h1 := congrArg (M.res _ hg) ha
  have h2 : ∀ t : Γ(M.Z, V), M.res _ hg (algebraMap Γ(M.Z, V) Γ(M.Z, M.Z.basicOpen g) t) = M.res V hne t :=
    fun t => M.res_resG (M.Z.basicOpen_le g) hg t
  rw [map_mul, map_pow, h2, h2, RatModel.res_resG, RatModel.res_apply, RatModel.res_apply, RatModel.res_apply] at h1
  obtain ⟨h3, h4⟩ := (RatModel.isUnit_O_iff _).1 ((RatModel.isUnit_valF_iff hwV g).2 hwg)
  exact ⟨_, (RatModel.mem_ringOn_iff_exists hne).2 ⟨a, rfl⟩, _,
    pow_mem ((RatModel.mem_ringOn_iff_exists hne).2 ⟨g, rfl⟩) n, pow_ne_zero _ h3,
    by rw [← inv_pow]; exact pow_mem h4 n, h1⟩
end GlobalTheory.UPoinc.LocSpread
