-- Prove2me | solution 1 for P2M_PositivityTheory_Xgn_SequenceProjection_om__stable_eb4021c2527a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:09:11.901356+00:00
-- url     : https://prove2.me/submissions/ea478875-a6ec-43cc-966b-1ad01fe5bc3c

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_af.hex_10.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceDifferentialsExist
import Definitions.hex_3a.hex_26.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceProjectionExists
import Theorems.hex_3d.hex_da.Thm_PositivityTheory_Xgn_SequenceProjection_pow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceProjection
open GlobalTheory.CompanionTheory.Ar.HT
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  (D : HTChart A K c p R N V)
namespace PositivityTheory.Xgn.SequenceProjection
theorem _root_.solution (a : 𝓞 E) {x : V} (hx : x ∈ D.om') : D.ρΩ a x ∈ D.om' := by
  have : D.om' ≤ D.om'.comap ((D.ρΩ a).restrictScalars A) := by
    refine sup_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨w, hw, e⟩ := D.h_lin a z
      have e' : D.ρΩ a (D.h z) = D.h (a • z) - ((p : A) ^ R) • w := by
        rw [e, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; abel
      change D.ρΩ a (D.h z) ∈ D.om'
      rw [e']
      exact D.om'.sub_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨_, rfl⟩)) (pow_mem D hw)
    · rintro _ ⟨z, hz, rfl⟩
      change D.ρΩ a (((p : A) ^ R) • z) ∈ D.om'
      rw [LinearMap.map_smul_of_tower]
      exact pow_mem D (D.om_stable a z hz)
  exact this hx
end PositivityTheory.Xgn.SequenceProjection
