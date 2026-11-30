-- Prove2me | solution 1 for GlobalTheory.T.lie_model_extends_over_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:27:42.116243+00:00
-- url     : https://prove2.me/submissions/07cf9094-5f12-41d5-8ecc-7115a3fd07ac

import Mathlib
import Definitions.hex_43.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExtendsOverDvr
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_ae.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExtendsOverDvrStatement
import Theorems.hex_98.hex_74.Thm_GlobalTheory_CompanionTheory_Relay_lie_model_extends_over_dvr
import Theorems.hex_8a.hex_09.Thm_PositivityTheory_Xgf_lie_model_extends_over_dvr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (K : Type) [Field K] (V : Subring K) [IsDomain V] [IsDiscreteValuationRing V] [IsFractionRing V K] (y : Sp K ⟶ Xo.XF c) (T : SAB H (Sp V)) (tK : SAB H (Sp K)) (m : SABMap tK Xo.univ.t (under y)) (m' : SABMap tK T (spMap (algebraMap V K))) (U : Type) [AddCommGroup U] [Module K U] (M : LieModel Xo.univ.t.G (under y) U) (ρ : 𝓞 E →+* Module.End K U) (σ : E →+* K) (I : Type) [Fintype I] (n r : ℕ) (e : Fin n ≃ I) (uV : Fin n → (epsAt (𝟙 (Sp V)) ⟶ T.G)) (u : I → U) (v : Fin r → U), M.IsActOf Xo.univ.t.act.act ρ → (∀ a : 𝓞 E, σ (a : E) ∈ V) → (∀ k, IsTanAt T.G _ (uV k)) → (∀ w, IsTanAt T.G _ w → ∃! cc : Fin n → V, IsComb cc uV w) → (∀ k, ∃ s : Sp (DualNumber K) ⟶ tK.G.left, s ≫ m.φ = (M.pt (u (e k))).left ∧ s ≫ m'.φ = spMap (dualMap (algebraMap V K)) ≫ (uV k).left) → LinearIndependent K v → Submodule.span V (Set.range u) ⊓ (HT.eigSp ρ σ).restrictScalars V = Submodule.span V (Set.range v) → LinearIndependent K u ∧ IsIntFrame m m' (σ.comp (algebraMap (𝓞 E) E)) (fun a => M.pt (v a)) := by
  first | exact @GlobalTheory.CompanionTheory.Relay.lie_model_extends_over_dvr | exact GlobalTheory.CompanionTheory.Relay.lie_model_extends_over_dvr | (intros; apply GlobalTheory.CompanionTheory.Relay.lie_model_extends_over_dvr <;> assumption)
end _root_.GlobalTheory.T
