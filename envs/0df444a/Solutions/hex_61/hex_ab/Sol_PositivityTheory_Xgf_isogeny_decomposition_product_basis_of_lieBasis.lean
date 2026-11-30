-- Prove2me | solution 1 for PositivityTheory.Xgf.isogeny_decomposition_product.basis_of_lieBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:48:07.54408+00:00
-- url     : https://prove2.me/submissions/38c8ef24-0aa9-44e1-b74d-e5cd46c928d0

import Definitions.hex_20.hex_6a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieIntA
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_1a.hex_2a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieIntB
import Theorems.hex_dc.hex_87.Thm_PositivityTheory_Xgf_isogeny_decomposition_product_toR_left
import Theorems.hex_3c.hex_46.Thm_PositivityTheory_Xgf_isogeny_decomposition_product_toR_tan
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_67.hex_90.Thm_PositivityTheory_Xgf_isogeny_decomposition_product_toAt_left
import Theorems.hex_c6.hex_ca.Thm_PositivityTheory_Xgf_isogeny_decomposition_product_toAt_tan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.isogeny_decomposition_product
variable {R : Type} [CommRing R]
namespace PositivityTheory.Xgf.isogeny_decomposition_product
theorem _root_.solution {A : Over (Sp R)} [GrpObj A] (v : epsR R ⟶ A) (hv : IsLieBasis ![v]) {E : Type}
    [AddCommGroup E] [Module R E] (M : LieModel A (𝟙 (Sp R)) E) :
    ∃ b : Module.Basis (Fin 1) R E, (M.pt (b 0)).left = v.left := by
  obtain ⟨e₀, he₀⟩ := M.onto (toAt v) (toAt_tan v (hv.1 0))
  have key : ∀ e, ∃! c : Fin 1 → R, IsLieComb c ![v] (toR (M.pt e)) :=
    fun e => hv.2 _ (toR_tan _ (M.tan e))
  have hsm : ∀ (c : R) e, (M.pt (c • e)).left = spMap (epsScaleR c) ≫ (M.pt e).left := fun c e => M.smul c e
  have comb : ∀ c : R, IsLieComb ![c] ![v] (toR (M.pt (c • e₀))) := by
    intro c
    refine ⟨![toR (M.pt (c • e₀))], fun i => ?_, ?_⟩
    · fin_cases i
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [toR_left, hsm, he₀, toAt_left]
    · simp
  have hinj : Function.Injective fun c : R => c • e₀ := by
    intro c c' h
    have h1 := (key (c • e₀)).unique (comb c) (by simpa [h] using comb c')
    simpa using congrFun h1 0
  have hsurj : Function.Surjective fun c : R => c • e₀ := by
    intro e
    obtain ⟨c, ⟨u, hu, hw⟩, -⟩ := key e
    refine ⟨c 0, M.inj (Over.OverMorphism.ext ?_)⟩
    have h0 := hu 0
    simp only [Matrix.cons_val_zero] at h0
    have hw' : (toR (M.pt e)).left = (u 0).left := by
      rw [hw]; simp [List.ofFn_succ]
    simp only
    rw [hsm, he₀, toAt_left, ← h0, ← hw', toR_left]
  let eqv : R ≃ₗ[R] E := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R E e₀) ⟨hinj, hsurj⟩
  refine ⟨(Module.Basis.singleton (Fin 1) R).map eqv, ?_⟩
  simp only [eqv, Module.Basis.map_apply, Module.Basis.singleton_apply]
  show (M.pt (LinearMap.toSpanSingleton R E e₀ 1)).left = v.left
  rw [LinearMap.toSpanSingleton_apply, one_smul, he₀, toAt_left]
end PositivityTheory.Xgf.isogeny_decomposition_product
