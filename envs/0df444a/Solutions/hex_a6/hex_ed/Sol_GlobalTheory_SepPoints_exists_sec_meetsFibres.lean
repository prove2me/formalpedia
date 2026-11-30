-- Prove2me | solution 1 for GlobalTheory.SepPoints.exists_sec_meetsFibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:55:14.305836+00:00
-- url     : https://prove2.me/submissions/3d4aaf0f-9cc7-4a9e-bac4-d24481d14a4d

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_46.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_87.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueSecEqMulGen
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SepPoints
namespace GlobalTheory.SepPoints
theorem _root_.solution (hS : SecBaseChangeSt) {S : Scheme.{0}} [IsLocallyNoetherian S]
    (P : PolAV S) [GeometricallyIntegral P.A.hom] (p : S) :
    ∃ V : S.Opens, p ∈ V ∧ ∃ θ : LB.Sec (LB.LinComb P.L
        (fun _ : Fin 1 => (snd (overRes (T := baseOver S) V) P.A).left) (fun _ => 1)),
      MeetsFibres (fst (overRes (T := baseOver S) V) P.A).left (nonzeroLocus θ) := by
  obtain ⟨V, hV, b, hb⟩ := hS S P 1 le_rfl p
  let i₀ : Fin (1 ^ P.g) := ⟨0, by simp⟩
  refine ⟨V, hV, b i₀, fun q => ?_⟩
  let B := overRes (T := baseOver S) V
  let K : Type := B.left.residueField q
  let t : Spec (CommRingCat.of K) ⟶ B.left := B.left.fromSpecResidueField q
  let b' : Fin (1 ^ P.g) → LB.Sec (LPow P.A P.L (1 : ℕ) (baseAt t)) := fun i =>
    EvVal.pullSec P.L (fun _ : Fin 1 => (snd B P.A).left) (fun _ => ((1 : ℕ) : ℤ))
      (homAt t ▷ P.A).left (fun _ => (snd (baseAt t) P.A).left)
      (fun _ => congrArg (fun q => q.left) (whiskerRight_snd (homAt t) P.A))
      (chart_le_res P.A P.L (homAt t ▷ P.A) (whiskerRight_snd (homAt t) P.A) (1 : ℕ)) (b i)
  have : Nontrivial Γ((baseAt t).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have hne := (hb K t b' fun i j => rfl).1.ne_zero i₀
  have : IsIntegral (baseAt t ⊗ P.A).left :=
    pullback_of_geometrically' GeometricallyIntegral.geometrically_isIntegral K _
  obtain ⟨j, hj⟩ : ∃ j, (b' i₀).f j ≠ 0 := by
    by_contra hn
    exact hne (Subtype.ext (funext fun j => not_not.1 fun h => hn ⟨j, h⟩))
  obtain ⟨z, hz⟩ : ∃ z, z ∈ (baseAt t ⊗ P.A).left.basicOpen ((b' i₀).f j) := by
    by_contra hn
    exact hj ((basicOpen_eq_bot_iff _).1 (eq_bot_iff.2 fun z hz => (hn ⟨z, hz⟩).elim))
  refine ⟨(homAt t ▷ P.A).left z, Opens.mem_iSup.2 ⟨j, ?_⟩, ?_⟩
  · have h := (SetLike.ext_iff.1 (Scheme.basicOpen_res _ _ _) z).1 hz
    exact (SetLike.ext_iff.1 (Scheme.preimage_basicOpen (homAt t ▷ P.A).left ((b i₀).f j)) z).2 h.2
  · have h : (fst B P.A).left ((homAt t ▷ P.A).left z) = t ((fst (baseAt t) P.A).left z) :=
      congrArg (fun q => q.left z) (whiskerRight_fst (homAt t) P.A)
    exact h.trans (Scheme.fromSpecResidueField_apply q _)
end GlobalTheory.SepPoints
