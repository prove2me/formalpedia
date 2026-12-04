-- Prove2me | solution 1 for PositivityTheory.HtPt.Cd.exists_basis_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:53.190206+00:00
-- url     : https://prove2.me/submissions/8a0ef49b-8b86-46be-b927-238d0c39d526

import Definitions.hex_fd.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartOfBasis
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_53.hex_35.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdChart
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_AddLaw_Represents_equiv
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_2a.hex_07.Thm_GlobalTheory_TorsorUnit_IsTorsorOn_of_equiv
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_f2.hex_a8.Thm_PositivityTheory_HtPt_Htat_lie_bc
import Theorems.hex_1d.hex_91.Thm_PositivityTheory_HtPt_Htat_lie_proj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cd
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCompare GlobalTheory.FrameTangent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
namespace PositivityTheory.HtPt.Cd
theorem _root_.solution {R : Type} [CommRing R] (x : Sp R ⟶ X0) (p : Ideal R) [p.IsPrime] :
    ∃ r ∉ p, ∃ n : ℕ, Nonempty (Module.Basis (Fin n) (Localization.Away r)
      (TanM (spMap (algebraMap R (Localization.Away r)) ≫ x) t.G)) := by
  have := t.semi.smooth
  obtain ⟨h1, h2, h3⟩ := PositivityTheory.HtPt.Htat.lie_proj X0 t.G R x _ (tanModel t x)
  have : Module.FinitePresentation R (TanM x t.G) := Module.finitePresentation_of_projective _ _
  have : Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl (TanM x t.G)) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨r, hr, hf, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl (TanM x t.G)) (Localization.AtPrime p)
  refine ⟨r, hr, ?_⟩
  let R' := Localization.Away r
  let L' := TanM (spMap (algebraMap R R') ≫ x) t.G
  obtain ⟨j, hj, hs, -⟩ := PositivityTheory.HtPt.Htat.lie_bc X0 t.G R R' x _ L' (tanModel t x) (tanModel t _)
  let _ : Module R L' := Module.compHom L' (algebraMap R R')
  have : IsScalarTower R R' L' := ⟨fun r a l => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let j₀ : TanM x t.G →ₗ[R] L' := { toFun := j, map_add' := j.map_add, map_smul' := fun a v => hs a v }
  have hbc := h3 R' L' (tanModel t _) j₀ hj
  have hbc' := IsLocalizedModule.isBaseChange (Submonoid.powers r) R'
    (LocalizedModule.mkLinearMap (Submonoid.powers r) (TanM x t.G))
  let e := hbc'.equiv.symm.trans hbc.equiv
  have hf' : Module.Free R' (LocalizedModule (Submonoid.powers r) (TanM x t.G)) := hf
  have : Module.Free R' L' := Module.Free.of_equiv e
  have : Module.Finite R' L' := Module.Finite.equiv hbc.equiv
  exact ⟨_, ⟨(Module.Free.chooseBasis R' L').reindex (Fintype.equivFin _)⟩⟩
end PositivityTheory.HtPt.Cd
