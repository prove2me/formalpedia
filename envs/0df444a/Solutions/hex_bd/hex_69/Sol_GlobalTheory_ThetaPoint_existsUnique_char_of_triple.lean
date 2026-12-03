-- Prove2me | solution 1 for GlobalTheory.ThetaPoint.existsUnique_char_of_triple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:31:10.258016+00:00
-- url     : https://prove2.me/submissions/66e61805-36f2-42af-b314-8a430ce39ecb

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_98.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHalfChar
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueThetaCharAtPoint
import Theorems.hex_70.hex_c5.Thm_GlobalTheory_ThetaPoint_top_le_pull_iff
import Theorems.hex_8e.hex_70.Thm_GlobalTheory_ThetaPoint_isThetaFrame_of_fibre
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_ThetaPoint_exists_fibre_of_isThetaFrame
import Theorems.hex_6c.hex_bb.Thm_GlobalTheory_ThetaPoint_int_eq_of_exp_div_eq
import Theorems.hex_62.hex_95.Thm_GlobalTheory_ThetaPoint_exists_hermForm_comp
import Theorems.hex_86.hex_42.Thm_GlobalTheory_ThetaPoint_mulVec_period_basis
import Theorems.hex_e5.hex_ae.Thm_GlobalTheory_CanTh_thetaChar_eq_theta
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_9d.hex_93.Thm_GlobalTheory_CubeValues_val_pullU
import Theorems.hex_1c.hex_c7.Thm_GlobalTheory_CubeValues_val_res
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c7.hex_74.Thm_GlobalTheory_LocalFibre_connectedSpace_sp
import Theorems.hex_95.hex_e3.Thm_GlobalTheory_ThetaPoint_exists_linearEquiv_lift
import Theorems.hex_46.hex_ea.Thm_GlobalTheory_ThetaPoint_exists_unique_half_char
import Theorems.hex_25.hex_07.Thm_GlobalTheory_ThetaPoint_isHolTo_fibre
import Theorems.hex_1b.hex_cc.Thm_GlobalTheory_ThetaPoint_isSymm_and_eq_imInv
import Theorems.hex_ef.hex_49.Thm_GlobalTheory_WeilExp_val_res
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_da.hex_40.Thm_GlobalTheory_weilIs_unique_fieldPoint
import Theorems.hex_a7.hex_af.Thm_P2M_GlobalTheory_valAt__rules_bb0546efa0f1
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_86.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_kTriv_pull
import Theorems.hex_b3.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_relAmple_pull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.ThetaPoint
open Matrix ReciprocityTheory.PTheta CanTh
namespace GlobalTheory.ThetaPoint
theorem _root_.solution (hT : ThetaUnifAV) (hmul : Out.MulNSt) {E : Type} [Field E] [NumberField E]
    [IsCMField E] {H : Host E} {S : Scheme.{0}} (t : SAB H S) (hp : IsProper t.G.hom)
    (hA : Out.RelAmple t.G t.PP.L) (hK : Out.KTriv t.G t.PP.L) {g m : ℕ} {La : Type} [AddCommGroup La]
    (EF : La → La → ℤ) (b₀ : Fin m → ℂ) (P : La →+ (Fin g → ℂ)) (y : (Fin m → ℂ) → (Sp ℂ ⟶ S))
    (e : ∀ b, (Fin g → ℂ) → (Over.mk (y b) ⟶ t.G)) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] La) (sgn : ℤˣ)
    (h τ : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ) (hadd : ∀ z w, e b₀ (z + w) = e b₀ z * e b₀ w)
    (hon : Function.Surjective (e b₀)) (hol : IsHolTo Set.univ fun z => (e b₀ z).left)
    (hker : ∀ z, e b₀ z = 1 ↔ z ∈ P.range)
    (hweil : ∀ (k : ℕ) (a a₂ : La) (c : ℂˣ), 0 < k →
      (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (EF a a₂ : ℂ) / k) →
      Out.WeilIs t.G t.PP.L k (e b₀ ((k : ℂ)⁻¹ • P a)) (e b₀ ((k : ℂ)⁻¹ • P a₂)) (unitOn c))
    (hbas : ∀ a b, EF (bas a) (bas b) = sgn * omegaStd a b) (hτ : ((τ b₀).map Complex.im).PosDef)
    (hh : ∀ k, (h b₀).mulVec (P (bas (Pi.single (.inl k) 1))) = Pi.single k 1 ∧
      (h b₀).mulVec (P (bas (Pi.single (.inr k) 1))) = (τ b₀).mulVec (Pi.single k 1)) :
    ∃ a b : Fin g → ℝ, (∀ i, a i = 0 ∨ a i = 1 / 2) ∧ (∀ i, b i = 0 ∨ b i = 1 / 2) ∧
      IsThetaFrame t.PP {b₀} y (fun b z => (e b z).left)
        (fun β z => thetaChar (τ β) (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) ((h β).mulVec z)) ∧
      ∀ a' b' : Fin g → ℝ, (∀ i, a' i = 0 ∨ a' i = 1 / 2) → (∀ i, b' i = 0 ∨ b' i = 1 / 2) →
        IsThetaFrame t.PP {b₀} y (fun b z => (e b z).left)
          (fun β z => thetaChar (τ β) (fun i => (a' i : ℂ)) (fun i => (b' i : ℂ)) ((h β).mulVec z)) →
        a' = a ∧ b' = b := by
  have hg := isGrpPullback_pullback t.G (y b₀)
  obtain ⟨hL, hr, ⟨c', w, hw, -⟩, hsym⟩ := Out.CubePf.cubePull S _ t.G _ (cubeMapOf hg) t.PP t.cub
  obtain ⟨-, ws, gs', -⟩ := hsym t.sym
  have semi := IsSemiAbelian.pullback (y b₀) t.G t.semi
  have := semi.smooth
  have := semi.geomConnected
  obtain ⟨U, hU, hc, -⟩ := exists_isAffineOpen_mem_and_subset (X := S) (U := ⊤)
    (x := y b₀ (default : PrimeSpectrum ℂ)) trivial
  have hy : ∀ x, y b₀ x ∈ U := fun x => (top_le_preimage_iff_mem _ U).2 hc trivial
  have := LocalFibre.connectedSpace_sp ℂ
  have : ConnectedSpace ((Over.pullback (y b₀)).obj t.G).left :=
    GeometricallyConnected.connectedSpace ((Over.pullback (y b₀)).obj t.G).hom (Scheme.Hom.isOpenMap _)
  obtain ⟨d, hd⟩ := exists_dim_of_preconnected ((Over.pullback (y b₀)).obj t.G).hom
    (eSec ((Over.pullback (y b₀)).obj t.G) (IsLocalRing.closedPoint ℂ))
  let A : Out.PolAV (Sp ℂ) :=
    { A := (Over.pullback (y b₀)).obj t.G, g := d, smoothDim := hd
      L := t.PP.L.pull (pullback.fst t.G.hom (y b₀)), isLB := hL
      ample := relAmple_pull hg.1 t.PP.isLB hL ((isGen_iff w).1 hw) U hU hy hA
      ktriv := kTriv_pull hg t.PP.isLB hL ((isGen_iff w).1 hw) hK
      isAb := ⟨inferInstance, inferInstance, MorphismProperty.of_isPullback (P := @IsProper) hg.1 hp, ‹_›⟩
      rigid := ⟨_, hr⟩
      sym := fun _ => ⟨⊤, trivial, gen_of_iso ((isGen_iff ws).1 gs') _⟩ }
  obtain ⟨u, Hm, χ, Ef, hAH, hrig, -, -, -, hsec, hE, hbij, hW⟩ := hT A _ hr
  let x : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ A.A) := fun z =>
    Over.homMk (pullback.lift (e b₀ z).left (𝟙 _) ((Over.w (e b₀ z)).trans (Category.id_comp _).symm))
      (pullback.lift_snd _ _ _)
  have x₁ : ∀ z, (x z).left ≫ pullback.fst t.G.hom (y b₀) = (e b₀ z).left := fun z => pullback.lift_fst _ _ _
  have x₂ : ∀ p : 𝟙_ (Over (Sp ℂ)) ⟶ A.A, p.left ≫ pullback.snd t.G.hom (y b₀) = 𝟙 _ := fun p => Over.w p
  have inj : ∀ {p q : 𝟙_ (Over (Sp ℂ)) ⟶ A.A},
      p.left ≫ pullback.fst t.G.hom (y b₀) = q.left ≫ pullback.fst t.G.hom (y b₀) → p = q := fun {p q} k =>
    Over.OverMorphism.ext (pullback.hom_ext k ((x₂ p).trans (x₂ q).symm))
  have idy : (𝟙_ (Over (Sp ℂ))).hom ≫ y b₀ = y b₀ := Category.id_comp _
  have xadd : ∀ z w, x (z + w) = x z * x w := fun z w => inj (by
    have k := hg.2 (𝟙_ _) (x z) (x w)
    rw [idy] at k
    rw [x₁, hadd]
    exact k _ _ (x₁ z).symm (x₁ w).symm)
  have xon : Function.Surjective x := fun p => by
    obtain ⟨z, hz⟩ := hon (Over.homMk (p.left ≫ pullback.fst t.G.hom (y b₀))
      ((Category.assoc _ _ _).trans ((congrArg _ pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ y b₀) (x₂ p)).trans (Category.id_comp _))))))
    exact ⟨z, inj ((x₁ z).trans (congrArg (fun q => q.left) hz))⟩
  have x0 : x 0 = 1 := by
    have := xadd 0 0
    rw [add_zero] at this
    exact mul_eq_left.1 this.symm
  have xker : ∀ z, x z = 1 ↔ z ∈ P.range := fun z => by
    rw [← hker, ← x0, ← (hker 0).2 P.range.zero_mem]
    exact ⟨fun k => Over.OverMorphism.ext ((x₁ z).symm.trans ((congrArg (fun q => q.left ≫ _) k).trans (x₁ 0))),
      fun k => inj ((x₁ z).trans ((congrArg (fun q => q.left) k).trans (x₁ 0).symm))⟩
  have : Countable La := bas.symm.injective.countable
  obtain ⟨F, hF⟩ := exists_linearEquiv_lift hmul A u x xadd xon
    (isHolTo_fibre hg.1 _ (fun z => x₂ (x z)) (by simpa only [x₁] using hol))
    ((Set.countable_range P).mono fun z hz => (xker z).1 hz)
  have hFΛ : ∀ z, F z ∈ u.Λ ↔ z ∈ P.range := fun z => by rw [← u.ker, hF, xker]
  have hEF : ∀ a a₂, (hermForm Hm (F (P a)) (F (P a₂))).im = EF a a₂ := fun a a₂ => by
    refine (hE ⟨_, (hFΛ _).2 ⟨a, rfl⟩⟩ ⟨_, (hFΛ _).2 ⟨a₂, rfl⟩⟩).symm.trans (congrArg _ ?_)
    refine int_eq_of_exp_div_eq fun k hk => ?_
    have k₁ := hW k ⟨_, (hFΛ _).2 ⟨a, rfl⟩⟩ ⟨_, (hFΛ _).2 ⟨a₂, rfl⟩⟩ (Units.mk0 _ (Complex.exp_ne_zero _)) hk rfl
    have k₂ := hweil k a a₂ (Units.mk0 _ (Complex.exp_ne_zero _)) hk rfl
    simp only [← map_smul, hF] at k₁
    have k₃ := weilIs_grpPullback_of_comm S _ t.G A.A (y b₀) _ t.PP.L A.L t.PP.isLB hL hg ⟨w, hw⟩ (𝟙_ _) k
      (x ((k : ℂ)⁻¹ • P a)) (x ((k : ℂ)⁻¹ • P a₂))
    rw [idy] at k₃
    exact congrArg Units.val (weilIs_unique_fieldPoint S t.G t.PP.L t.PP.isLB ℂ (y b₀) k _ _ _ _
      ((k₃ _ _ _ (x₁ _).symm (x₁ _).symm).1 k₁) k₂)
  have hsurj : Function.Surjective (h b₀).mulVec := fun z =>
    ⟨∑ i, z i • P (bas (Pi.single (.inl i) 1)), by
      simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, (hh _).1]
      ext j
      simp [Finset.sum_apply, Pi.single_apply]⟩
  let k : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ) := LinearEquiv.ofBijective (h b₀).mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.2 (Matrix.mulVec_surjective_iff_isUnit.1 hsurj), hsurj⟩
  have hk : ∀ z, k z = h b₀ *ᵥ z := fun z => rfl
  have hkP : ∀ v : Fin g ⊕ Fin g → ℤ, k (P (bas v)) =
      (fun i => (v (.inl i) : ℂ)) + τ b₀ *ᵥ fun i => (v (.inr i) : ℂ) := mulVec_period_basis P bas hh
  obtain ⟨M, hM, hMf⟩ := exists_hermForm_comp (k.symm.trans F).toLinearMap hAH.1
  have hMk : ∀ z w, hermForm Hm (F z) (F w) = hermForm M (k z) (k w) := fun z w => by
    rw [← hMf]; simp
  have hMb : ∀ v v', (hermForm M (k (P (bas v))) (k (P (bas v')))).im = ((sgn : ℤ) : ℝ) * omegaStd v v' :=
    fun v v' => by rw [← hMk, hEF, hbas, Int.cast_mul]
  obtain ⟨hs, rfl⟩ := isSymm_and_eq_imInv (s := ((sgn : ℤ) : ℝ)) hM
    (fun z hz => by
      rw [← hMf]
      exact hAH.2.1 _ fun k0 => hz ((k.symm.trans F).map_eq_zero_iff.1 k0)) hτ
    (by rcases Int.units_eq_one_or sgn with rfl | rfl <;> simp)
    (fun i j => by
      rw [← (hh i).1, ← (hh j).1, ← hk, ← hk, hMb]
      simp [omegaStd])
    (fun i j => by
      rw [← (hh i).1, ← (hh j).2, ← hk, ← hk, hMb]
      by_cases hij : i = j <;> simp [omegaStd, Pi.single_apply, hij, eq_comm])
    (fun i j => by
      rw [← (hh i).2, ← (hh j).2, ← hk, ← hk, hMb]
      simp [omegaStd])
  obtain ⟨a, b, ha, hb, ⟨fr, hfr, hfr0, hsf⟩, huniq⟩ := exists_unique_half_char A u hAH
    (fun θ hθ => ((hsec 1).2 θ hθ).exists) hE hbij F k hs hτ hMk (fun z => by
      rw [hFΛ]
      constructor
      · rintro ⟨l, rfl⟩
        obtain ⟨v, rfl⟩ := bas.surjective l
        exact ⟨_, _, hkP v⟩
      · rintro ⟨m, n, hz⟩
        exact ⟨bas (Sum.elim m n), k.injective ((hkP _).trans hz.symm)⟩)
  simp only [hF] at hfr hsf huniq
  refine ⟨a, b, ha, hb, isThetaFrame_of_fibre t.PP b₀ y _ _ (fun z => (x z).left) x₁ (fun z => x₂ _) hfr
    (fun j hj => ?_) (by simp only [thetaChar_eq_theta]; exact hsf), fun a' b' ha' hb' hth => ?_⟩
  · have e0 : eSec A.A = (x 0).left := by
      rw [x0, Hom.one_def]
      simp [eSec]
    have hch : ⊤ ≤ (𝟙 (Sp ℂ) : Sp ℂ ⟶ _) ⁻¹ᵁ (A.L.pull (eSec A.A)).U fun _ _ => j := by
      refine (top_le_pull_iff _ _ _ _).2 ((top_le_pull_iff _ _ _ _).2 ?_)
      rw [Category.id_comp, e0, x₁]
      exact hj
    refine (hfr0 _).trans ((hrig (fun _ _ => j) fun p hp => hch hp).trans ?_)
    refine (CubeValues.val_res _ valAt'_rules _ hch _).trans ((CubeValues.val_pullU _ valAt'_rules _ _ _).trans ?_)
    rw [Category.id_comp]
    rfl
  · obtain ⟨fr', h1, h2⟩ := exists_fibre_of_isThetaFrame t.PP b₀ y _ _ (fun z => (x z).left) x₁ (fun z => x₂ _) hth
    exact huniq a' b' ha' hb' fr' h1 (by simp only [thetaChar_eq_theta] at h2; exact h2)
end GlobalTheory.ThetaPoint
