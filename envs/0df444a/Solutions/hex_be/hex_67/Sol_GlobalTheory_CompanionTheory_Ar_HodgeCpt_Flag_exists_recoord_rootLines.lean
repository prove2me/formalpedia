-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeCpt.Flag.exists_recoord_rootLines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:59:52.041215+00:00
-- url     : https://prove2.me/submissions/b78ff84d-220b-4abf-bc75-9128eb21ea07

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b8.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
import Definitions.hex_89.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTensorPowerLineBundleStatement
import Definitions.hex_d7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBlockRefinementLinesStatement
import Definitions.hex_85.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBlockRefinement
import Theorems.hex_92.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Lat_IsFlagVBOn_isVBOn_gr_inter
import Theorems.hex_e0.hex_2b.Thm_GlobalTheory_T_exists_block_refinement_lines
import Theorems.hex_4a.hex_47.Thm_GlobalTheory_T_lattice_tensor_power_line_bundle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
namespace HodgeCpt.Flag
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (Fl : 𝔐.Flag), ∃ (K' : Type) (_ : Fintype K') (J' : K' → Type) (_ : ∀ k, Fintype (J' k)) (y' : (Σ k, J' k) → Ω) (κ : K → K') (v : ∀ k, J k ≃ J' (κ k)) (tie' : CoordTie ℤ 𝔐.ξ fun c' : (k : K') → J' k => ∏ k, y' ⟨k, c' k⟩) (xdeg : CMType H × Fin (D.p + D.q) → K' → ℤ) (e : CMType H × Fin (D.p + D.q) → Ω), Function.Injective κ ∧ (∀ k i, y' ⟨κ k, v k i⟩ = y ⟨k, i⟩) ∧ ∀ r, (Fl.rootLat r).IsDegOn Set.univ y' (xdeg r) (e r) := by
  intro E _ _ _ H D l Xo c O _ β Y S Ω _ K _ J _ y 𝔐 Fl
  classical
  haveI : Fintype (CMType H) := Fintype.ofFinite _
  have hlin : ∀ s, LinearIndependent Ω (Fl.b s) := by
    intro s
    letI := 𝔐.fn.toAlgebra
    obtain ⟨_, _, _, _, _, h4, _⟩ := Fl.generic
    exact h4 s
  have hgr : ∀ s i, ((𝔐.V s).gr (Fl.b s) i).IsVBOn Set.univ 1 ⊤ := fun s i =>
    (Lat.IsFlagVBOn.isVBOn_gr_inter _ _ _ _ _ _ _ (Fl.b s) (hlin s) (Fl.sub s)).2.1 i
  have hroot : ∀ r, (Fl.rootLat r).IsVB 1 ⊤ := fun r =>
    (GlobalTheory.T.lattice_tensor_power_line_bundle _ _ _ Unit _ Set.univ (fun _ => hgr _ _) _).1
  obtain ⟨K', fK, J', fJ, y', κ, v, hκ, hv, tie', h⟩ :=
    GlobalTheory.T.exists_block_refinement_lines 𝔐.X Ω 𝔐.ξ K J y (CMType H × Fin (D.p + D.q)) Fl.rootLat 𝔐.tie hroot
  choose xdeg e hdeg using h
  exact ⟨K', fK, J', fJ, y', κ, v, tie', xdeg, e, hκ, hv, hdeg⟩
end HodgeCpt.Flag
end GlobalTheory.CompanionTheory.Ar
