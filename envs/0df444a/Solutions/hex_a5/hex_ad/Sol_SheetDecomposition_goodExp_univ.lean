-- Prove2me | solution 1 for SheetDecomposition.goodExp_univ
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:20:31.572856+00:00
-- url     : https://prove2.me/submissions/b410baa6-d7e5-443b-ab5d-395d24e5d64c

import Definitions.hex_da.hex_48.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVecA
import Definitions.hex_7d.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyPeriodRiemannLattice
import Definitions.hex_f1.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTangentVectorsAffineOpen
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_82.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModelOfIsLieBasis
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Theorems.hex_de.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FibreAtPeriod_fibreLatVec_of_period
import Theorems.hex_c6.hex_28.Thm_GlobalTheory_VerticalDeriv_isDerivAt0_vertical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.VerticalDeriv GlobalTheory.FibreDeriv
theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
    {Xo : Moduli D l} {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)} (FU : FamilyUnif Xo σ ty) (i : Fin FU.n)
    (R : RiemLat E g (FU.Di i).La) (P : (FU.Di i).La →+ (Fin g → ℂ)) (h : Matrix (Fin g) (Fin g) ℂ)
    (hP : IsPeriod (FU.Di i) ty P) (hR : R.form = (FU.Di i).EF) (hd : IsUnit h.det) (hPh : ∀ x, P x = h *ᵥ R.P x)
    (hol : IsHolTo Set.univ fun ζ => (FU.ex i P ζ).left) :
    GoodExp Xo.univ.t (FU.u i P) R (fun x => h *ᵥ x) fun ζ => (FU.ex i P ζ).left := by
  have hv : ∀ ζ, (FU.ex i P ζ).left ≫ Xo.univ.t.G.hom = FU.u i P := fun ζ => Over.w _
  refine ⟨hol, hv, ?_, fun w₁ w₂ u h₁ h₂ => ?_, fun u hu h0 => ?_, fun A₀ x v hx => ?_⟩
  · exact congrArg (fun a => a.left) ((FU.ex_ker i P hP 0).2 (zero_mem _))
  · exact ((FU.ex_diff i P hP).2 (Over.homMk u (isDerivAt0_vertical _ _ hv h₁)) h₁.1).unique h₁ h₂
  · exact ((FU.ex_diff i P hP).2 (Over.homMk u hu) h0).exists
  · exact FibreAtPeriod.fibreLatVec_of_period E H D l Xo σ g ty FU i R P h hP hR hd hPh A₀ x v hx
