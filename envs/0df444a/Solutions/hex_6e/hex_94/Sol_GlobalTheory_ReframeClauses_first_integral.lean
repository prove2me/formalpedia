-- Prove2me | solution 1 for GlobalTheory.ReframeClauses.first_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:25:16.491392+00:00
-- url     : https://prove2.me/submissions/713aad56-53a8-4518-a38e-8a30cb21e0df

import Mathlib
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneralizedScalarsNumberField
import Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_39.hex_f7.Thm_Formalism_L2_PjFree_isCombAt_exists
import Theorems.hex_61.hex_68.Thm_Formalism_L2_PjFree_isCombAt_single
import Theorems.hex_ee.hex_e6.Thm_Formalism_L2_PjFree_isCombAt_unique
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_93.hex_3d.Thm_P2M_Formalism_L2_Pj_iwasawa__f83cbdce79a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ReframeClauses
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open Formalism.L2.PjFree (FrBaseChg ReFrame XoNumPt TanLin SClause IntRebase)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)
variable {Xo c}
namespace GlobalTheory.ReframeClauses
theorem _root_.solution (hT : TanLin Xo) (hR : IntRebase Xo c) (hU : IntDiagUnit Xo c) (T : CDVR)
    (io : c.F →+* T.Fr) (y z : IntFr Xo c T io) : letI := io.toAlgebra
    z.1.x = y.1.x → ∀ (τ : E →+* ℂ) (i : Fin (Dw.mult τ)), (∀ j, i ≤ j) → ∀ a : Fin (Dw.mult τ) → T.Fr,
      IsCombAt y.1.x (y.1.u τ) a (z.1.u τ i) → ∀ j, a j ∈ Set.range (algebraMap T.V T.Fr) := by
  let _ := io.toAlgebra
  intro hx
  have tz : ∀ τ i, IsTanAt y.1.x (z.1.u τ i) := fun τ i => hx ▸ z.1.tan τ i
  have ty : ∀ τ i, IsTanAt z.1.x (y.1.u τ i) := fun τ i => hx ▸ y.1.tan τ i
  choose a ha using fun τ i => (y.1.basis τ (z.1.u τ i) (tz τ i) (z.1.eig τ i)).exists
  choose b hb using fun τ i => (z.1.basis τ (y.1.u τ i) (ty τ i) (y.1.eig τ i)).exists
  let A : ∀ τ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) T.Fr := fun τ => Matrix.of fun j i => a τ i j
  have hAB : ∀ τ, A τ * (Matrix.of fun j i => b τ i j) = 1 := fun τ => by
    ext j i
    have hc := hT T.Fr y.1.x (y.1.u τ) (y.1.tan τ) (z.1.u τ) (A τ) (b τ i) (y.1.u τ i) (ha τ) (hx ▸ hb τ i)
    have := congrFun ((y.1.basis τ _ (y.1.tan τ i) (y.1.eig τ i)).unique hc
      (Formalism.L2.PjFree.isCombAt_single (y.1.tan τ) i)) j
    rw [Matrix.one_apply, ← Pi.single_apply, ← this]
    rfl
  have hdet : ∀ τ, (A τ).det ≠ 0 := fun τ => (Matrix.isUnit_det_of_right_inverse (hAB τ)).ne_zero
  choose k N hk hN hNd hAN using fun τ => iwasawa' (V := T.V) (A τ) (hdet τ)
  obtain ⟨y'', t0, hx'', hu'', hs''⟩ := hR T io y z.1 hx k hk
  have hb : FrBor (fun o => Option.casesOn o t0 (fun p => Units.mk0 (N p.1 p.2 p.2) (hNd p.1 p.2))) z.1 y''.1 := by
    refine ⟨hx'', fun τ i => ⟨fun j => N τ j i, rfl, fun j hij => hN τ hij, ?_⟩, hs''⟩
    obtain ⟨w', hw'⟩ := Formalism.L2.PjFree.isCombAt_exists (z.1.tan τ) (fun j => N τ j i)
    have hc := hT T.Fr y.1.x (y.1.u τ) (y.1.tan τ) (z.1.u τ) (A τ) (fun j => N τ j i) w' (ha τ) (hx ▸ hw')
    have hkc : (A τ).mulVec (fun j => N τ j i) = fun j => algebraMap T.V T.Fr (k τ j i) :=
      funext fun j => congrFun (congrFun (hAN τ) j) i
    rw [hkc] at hc
    rw [← Formalism.L2.PjFree.isCombAt_unique hc (hu'' τ i)]
    exact hw'
  intro τ i hi a' ha' j
  have hv : valV T.V (N τ i i) = 1 := hU T io z y'' _ hb (some ⟨τ, i⟩)
  have e : a τ i j * N τ i i = algebraMap T.V T.Fr (k τ j i) := by
    refine Eq.trans ?_ (congrFun (congrFun (hAN τ) j) i)
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun r _ hr => by
      rw [hN τ (lt_of_le_of_ne (hi r) hr.symm), mul_zero]) (fun h => absurd (Finset.mem_univ i) h)]
    rfl
  rw [(y.1.basis τ _ (tz τ i) (z.1.eig τ i)).unique ha' (ha τ i)]
  refine IsDiscreteValuationRing.exists_lift_of_le_one (A := T.V) (K := T.Fr) ?_
  have h1 : valV T.V (a τ i j * N τ i i) ≤ 1 := by
    rw [e]; exact HeightOneSpectrum.valuation_le_one _ _
  rwa [map_mul, hv, _root_.mul_one] at h1
end GlobalTheory.ReframeClauses
