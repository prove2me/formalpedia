-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Relay.cusp_intersection_positive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:52:33.440702+00:00
-- url     : https://prove2.me/submissions/bbf85dbc-c4fe-45d5-8524-a85784e73a02

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_01.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeIPOfFibreLatVec
import Definitions.hex_7e.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeMiddle
import Definitions.hex_0d.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousHermitianMatrixFamilyStatement
import Definitions.hex_ff.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetEigenFramePlurisubharmonicStatement
import Definitions.hex_a8.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeBoundStatement
import Definitions.hex_63.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionBoundStatement
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocalStatement
import Definitions.hex_27.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspIntersectionPositive
import Theorems.hex_0c.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_CorrPsh_near_all
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_9a.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_CuspCorrespondence_isOpen_offBd
import Theorems.hex_96.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SncPiece_isOpen_offBd
import Theorems.hex_d0.hex_b6.Thm_GlobalTheory_T_plurisubharmonic_local
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.CorrPsh
open ReciprocityTheory.AnForm.A (IsPsh)
open _root_.Metric GlobalTheory.CompanionTheory.Ar.Cusp.CuspCorrespondence
open GroundTheory.Heights₂.Heights.Regular (logCover expCover)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
  {Xo : ∀ l : Tor.Level H, Moduli D l} {l : Tor.Level H} {c : Coeff l}
  {Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)} {II : IntersectionSystem} {K : Type} [Fintype K]
  {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : _root_.GlobalTheory.CompanionTheory.Ar.CMType H → Type}
  [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {Dc : ComponentData II (_root_.GlobalTheory.CompanionTheory.Ar.CMType H) K J Ω W} {Hd : HodgeData Dc} {S₀ : Finset ℕ}
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.Ar.Cusp.CorrPsh
namespace _root_.GlobalTheory.CompanionTheory.Relay
theorem _root_.solution : Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H) (Xo : ∀ l : Tor.Level H, Moduli D l) (l : Tor.Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) (II : IntersectionSystem) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : _root_.GlobalTheory.CompanionTheory.Ar.CMType H → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (Dc : ComponentData II (_root_.GlobalTheory.CompanionTheory.Ar.CMType H) K J Ω W) (Hd : HodgeData Dc) (S₀ : Finset ℕ) (Or : CptOrigin Y S₀ Dc Hd) (U : ((Σ k, J k) → ℂ) → ℝ), Or.𝔐.IsCuspWeight Or.sm U → ChartPsh Dc (phMu Hd) ∧ ChartCont Dc (phMu Hd) ∧ ChartPsh Dc (corrW Hd U) ∧ ChartCont Dc (corrW Hd U) := by
  intro hG E _ _ _ _ H D Xo l c Y II K _ J _ Ω _ _ W _ _ Dc Hd S₀ Or U hU
  refine ⟨fun a => GlobalTheory.T.plurisubharmonic_local _ _ _ (isOpen_offBd Dc a) fun t ht => ?_, fun a t ht => ?_,
    fun a => GlobalTheory.T.plurisubharmonic_local _ _ _ (isOpen_offBd Dc a) fun t ht => ?_, fun a t ht => ?_⟩
  · obtain ⟨V, h1, h2, h3, -⟩ := (near_all hG Or hU a t ht).1
    exact ⟨V, h1, h2, h3⟩
  · obtain ⟨V, h1, h2, -, h3⟩ := (near_all hG Or hU a t ht).1
    exact (h3.continuousAt (h1.mem_nhds h2)).continuousWithinAt
  · obtain ⟨V, h1, h2, h3, -⟩ := (near_all hG Or hU a t ht).2
    exact ⟨V, h1, h2, h3⟩
  · obtain ⟨V, h1, h2, -, h3⟩ := (near_all hG Or hU a t ht).2
    exact (h3.continuousAt (h1.mem_nhds h2)).continuousWithinAt
end _root_.GlobalTheory.CompanionTheory.Relay
end GlobalTheory.CompanionTheory.Ar.Cusp.CorrPsh
