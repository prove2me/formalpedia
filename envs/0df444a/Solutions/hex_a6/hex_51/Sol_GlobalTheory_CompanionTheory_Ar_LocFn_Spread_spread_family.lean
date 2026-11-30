-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.Spread.spread_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:45:39.990068+00:00
-- url     : https://prove2.me/submissions/dad65475-bb43-476c-ac30-5a0646bff045

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EigenBasisIffTangentBasis
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsTangentVectorBasisAtPointBaseChange
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_dd.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointMultiplicityCompat
import Theorems.hex_3e.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_dualMap_comp
import Theorems.hex_d0.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_Tied_unique_left
import Theorems.hex_7b.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_Tied_pull
import Theorems.hex_fc.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_comb_total_iff
import Theorems.hex_26.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_isTanAt_of_comb
import Theorems.hex_4e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_tan_pull
import Theorems.hex_eb.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Spread_tan_family
import Theorems.hex_20.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SameVec_unique
import Theorems.hex_50.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SameVec_unique_left
import Theorems.hex_f7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_zPt_fst
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_d1.hex_59.Thm_GlobalTheory_Frames_ChgBC_isCombAt_pull
import Theorems.hex_5f.hex_fa.Thm_GlobalTheory_Frames_ChgBC_spMap_comp_ring
import Theorems.hex_71.hex_4d.Thm_GlobalTheory_Frames_eigBasis_iff_tanBasis
import Theorems.hex_2d.hex_e8.Thm_GlobalTheory_Frames_tanBasis_baseChange
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_f2.Thm_GlobalTheory_SqZero_dualMap_comp
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Spread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Spread
theorem _root_.solution (Y : Model Xo c β) {S : Type} [CommRing S] [Algebra c.F S] (z : Formalism.L2.Pj.FrPt Xo c S)
    (q : Ideal S) [q.IsPrime] {R : Type} [CommRing R] (x : Sp R ⟶ Y.X) (θ : R →+* Localization.AtPrime q)
    (σ : E →+* ℂ) (e : Fin (D.mult σ) → (epsAt x ⟶ Y.t.G))
    (C : Matrix (Fin (D.mult σ)) (Fin (D.mult σ)) (Localization.AtPrime q)) (g₀ : S)
    (θ₀ : R →+* Localization.Away g₀) (ι : Localization.Away g₀ →+* Localization.AtPrime q)
    (hι : ι.comp (algebraMap S _) = algebraMap S _) (hιθ : ι.comp θ₀ = θ)
    (hθ₀ : spMap θ₀ ≫ x = spMap (algebraMap S (Localization.Away g₀)) ≫ zPt z ≫ Y.j)
    (ht : ∀ i, IsTanAt Y.t.G x (e i)) (hC : IsUnit C.det)
    (hyp : ∀ i, ∃ V : Sp (DualNumber (Localization.AtPrime q)) ⟶ Xo.univ.t.G.left,
      Tied Y (spMap (algebraMap S (Localization.AtPrime q)) ≫ zPt z) V
        (spMap (Formalism.L2.Pj.dualMap θ) ≫ (e i).left) ∧
      Formalism.L2.Pj.IsCombAt (spMap (algebraMap S (Localization.AtPrime q)) ≫ z.x)
        (fun k => spMap (Formalism.L2.Pj.dualMap (algebraMap S (Localization.AtPrime q))) ≫ z.u σ k) (C i) V) :
    ∃ (Z : Finset (Localization.Away g₀)) (d : Localization.Away g₀), (∀ b ∈ Z, ι b = 0) ∧ IsUnit (ι d) ∧
      ∀ (B : Type) [CommRing B] (ρ : Localization.Away g₀ →+* B), (∀ b ∈ Z, ρ b = 0) → IsUnit (ρ d) →
        ∃ C' : Matrix (Fin (D.mult σ)) (Fin (D.mult σ)) B, IsUnit C'.det ∧
          ∀ i, ∃ V : Sp (DualNumber B) ⟶ Xo.univ.t.G.left,
            Tied Y (spMap (ρ.comp (algebraMap S _)) ≫ zPt z) V
              (spMap (Formalism.L2.Pj.dualMap (ρ.comp θ₀)) ≫ (e i).left) ∧
            Formalism.L2.Pj.IsCombAt (spMap (ρ.comp (algebraMap S _)) ≫ z.x)
              (fun k => spMap (Formalism.L2.Pj.dualMap (ρ.comp (algebraMap S _))) ≫ z.u σ k) (C' i) V := by
  classical
  let φ₀ := algebraMap S (Localization.Away g₀)
  let φT := algebraMap S (Localization.AtPrime q)
  let n := Fintype.card (Σ τ : E →+* ℂ, Fin (D.mult τ))
  let ee : Fin n ≃ Σ τ : E →+* ℂ, Fin (D.mult τ) := (Fintype.equivFin _).symm
  have hB : GlobalTheory.Frames.TanBasis z.x (fun j => z.u (ee j).1 (ee j).2) :=
    (GlobalTheory.Frames.eigBasis_iff_tanBasis E H D l Xo c S z.x z.u n ee z.tan z.eig).1 z.basis
  have hB₀ := GlobalTheory.Frames.tanBasis_baseChange E H D l Xo S _ φ₀ z.x n _ hB
  have hBT := GlobalTheory.Frames.tanBasis_baseChange E H D l Xo S _ φT z.x n _ hB
  have hv : ∀ i, ∃ V₀, Tied Y (spMap φ₀ ≫ zPt z) V₀ (spMap (Formalism.L2.Pj.dualMap θ₀) ≫ (e i).left) ∧
      Formalism.L2.Pj.IsTanAt (spMap φ₀ ≫ z.x) V₀ := by
    intro i
    obtain ⟨V, h1, h2⟩ := tan_pull Y θ₀ (spMap φ₀ ≫ zPt z) (by rw [hθ₀, Category.assoc]) (e i) (ht i)
    refine ⟨V, h1, ?_⟩
    rwa [Category.assoc, zPt_fst] at h2
  choose V₀ hV₀ hV₀t using hv
  choose a ha hau using fun i => hB₀.2 (V₀ i) (hV₀t i)
  have hι' : ι.comp φ₀ = φT := hι
  let sg : Fin (D.mult σ) → ∀ τ : E →+* ℂ, Fin (D.mult τ) → Localization.AtPrime q := fun i =>
    Pi.single (M := fun τ : E →+* ℂ => Fin (D.mult τ) → Localization.AtPrime q) σ (C i)
  have hsgσ : ∀ i, sg i σ = C i := fun i => Pi.single_eq_same _ _
  have hsg0 : ∀ i τ, τ ≠ σ → sg i τ = 0 := fun i τ h => Pi.single_eq_of_ne h _
  have key : ∀ i j, ι (a i j) = sg i (ee j).1 (ee j).2 := by
    intro i j
    obtain ⟨V, hVt, hVc⟩ := hyp i
    have h1 := Tied.pull ι (hV₀ i)
    have hy : spMap ι ≫ spMap φ₀ ≫ zPt z = spMap φT ≫ zPt z := by
      rw [← Category.assoc, GlobalTheory.Frames.ChgBC.spMap_comp_ring, hι']
    have hv' : spMap (Formalism.L2.Pj.dualMap ι) ≫ spMap (Formalism.L2.Pj.dualMap θ₀) ≫ (e i).left =
        spMap (Formalism.L2.Pj.dualMap θ) ≫ (e i).left := by
      rw [← Category.assoc, GlobalTheory.Frames.ChgBC.spMap_comp_ring, dualMap_comp, hιθ]
    rw [hy, hv'] at h1
    have hVV := Tied.unique_left h1 hVt
    have hxT : spMap φT ≫ z.x = spMap ι ≫ spMap φ₀ ≫ z.x := by
      rw [← Category.assoc, GlobalTheory.Frames.ChgBC.spMap_comp_ring, hι']
    have c1 : Formalism.L2.Pj.IsCombAt (spMap φT ≫ z.x)
        (fun j => spMap (Formalism.L2.Pj.dualMap φT) ≫ z.u (ee j).1 (ee j).2) (fun j => ι (a i j)) V :=
      GlobalTheory.Frames.ChgBC.isCombAt_pull ι hxT
        (fun j => by rw [← Category.assoc, GlobalTheory.Frames.ChgBC.spMap_comp_ring, dualMap_comp, hι']) hVV.symm (ha i)
    have hT := tan_family (uu := fun τ k => spMap (Formalism.L2.Pj.dualMap φT) ≫ z.u τ k) ee hBT
    have c2 : Formalism.L2.Pj.IsCombAt (spMap φT ≫ z.x)
        (fun j => spMap (Formalism.L2.Pj.dualMap φT) ≫ z.u (ee j).1 (ee j).2)
        (fun j => sg i (ee j).1 (ee j).2) V :=
      (comb_total_iff _ (fun τ k => spMap (Formalism.L2.Pj.dualMap φT) ≫ z.u τ k) hT ee (sg i) σ (hsg0 i) V).2
        (by rw [hsgσ]; exact hVc)
    have hVtan := isTanAt_of_comb hBT.1 c1
    exact congrFun ((hBT.2 V hVtan).unique c1 c2) j
  let M : Matrix (Fin (D.mult σ)) (Fin (D.mult σ)) (Localization.Away g₀) :=
    fun i k => a i (ee.symm ⟨σ, k⟩)
  have hM : ∀ i k, ι (M i k) = C i k := by
    intro i k
    have h1 := key i (ee.symm ⟨σ, k⟩)
    have h2 : ∀ p : (Σ τ : E →+* ℂ, Fin (D.mult τ)), p = ⟨σ, k⟩ → sg i p.1 p.2 = C i k := by
      rintro _ rfl
      exact congrFun (hsgσ i) k
    exact h1.trans (h2 _ (ee.apply_symm_apply _))
  refine ⟨Finset.univ.image (fun p : Fin (D.mult σ) × Fin n =>
    if (ee p.2).1 = σ then 0 else a p.1 p.2), M.det, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 hb
    dsimp only
    split_ifs with h
    · exact map_zero ι
    · rw [key, hsg0 i _ h]
      rfl
  · have h1 : ι M.det = C.det := by
      rw [RingHom.map_det]
      congr 1
      ext i k
      exact hM i k
    rw [h1]
    exact hC
  · intro B _ ρ hZ hd
    have hρ0 : ∀ i j, (ee j).1 ≠ σ → ρ (a i j) = 0 := by
      intro i j h
      exact hZ (a i j) (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, by simp [h]⟩)
    have hBB := GlobalTheory.Frames.tanBasis_baseChange E H D l Xo S B (ρ.comp φ₀) z.x n _ hB
    refine ⟨M.map ρ, ?_, fun i => ⟨spMap (Formalism.L2.Pj.dualMap ρ) ≫ V₀ i, ?_, ?_⟩⟩
    · have h1 : (M.map ρ).det = ρ M.det := by
        rw [RingHom.map_det]
        rfl
      rw [h1]
      exact hd
    · have h1 := Tied.pull ρ (hV₀ i)
      have hy : spMap ρ ≫ spMap φ₀ ≫ zPt z = spMap (ρ.comp φ₀) ≫ zPt z := by
        rw [← Category.assoc, GlobalTheory.Frames.ChgBC.spMap_comp_ring]
      have hv' : spMap (Formalism.L2.Pj.dualMap ρ) ≫ spMap (Formalism.L2.Pj.dualMap θ₀) ≫ (e i).left =
          spMap (Formalism.L2.Pj.dualMap (ρ.comp θ₀)) ≫ (e i).left := by
        rw [← Category.assoc, GlobalTheory.Frames.ChgBC.spMap_comp_ring, dualMap_comp]
      rw [hy, hv'] at h1
      exact h1
    · let A : ∀ τ : E →+* ℂ, Fin (D.mult τ) → B := fun τ k => ρ (a i (ee.symm ⟨τ, k⟩))
      have hA0 : ∀ τ, τ ≠ σ → A τ = 0 := by
        intro τ h
        funext k
        refine hρ0 i _ ?_
        rw [ee.apply_symm_apply]
        exact h
      have hx : spMap (ρ.comp φ₀) ≫ z.x = spMap ρ ≫ spMap φ₀ ≫ z.x := by
        rw [← Category.assoc, GlobalTheory.Frames.ChgBC.spMap_comp_ring]
      have c1 : Formalism.L2.Pj.IsCombAt (spMap (ρ.comp φ₀) ≫ z.x)
          (fun j => spMap (Formalism.L2.Pj.dualMap (ρ.comp φ₀)) ≫ z.u (ee j).1 (ee j).2) (fun j => ρ (a i j))
          (spMap (Formalism.L2.Pj.dualMap ρ) ≫ V₀ i) :=
        GlobalTheory.Frames.ChgBC.isCombAt_pull ρ hx
          (fun j => by rw [← Category.assoc, GlobalTheory.Frames.ChgBC.spMap_comp_ring, dualMap_comp]) rfl (ha i)
      have hAe : (fun j => ρ (a i j)) = fun j => A (ee j).1 (ee j).2 := by
        funext j
        simp [A]
      rw [hAe] at c1
      exact (comb_total_iff _ (fun τ k => spMap (Formalism.L2.Pj.dualMap (ρ.comp φ₀)) ≫ z.u τ k)
        (tan_family (uu := fun τ k => spMap (Formalism.L2.Pj.dualMap (ρ.comp φ₀)) ≫ z.u τ k) ee hBB) ee A σ hA0 _).1 c1
end GlobalTheory.CompanionTheory.Ar.LocFn.Spread
