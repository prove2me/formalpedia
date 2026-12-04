-- Prove2me | solution 1 for GlobalTheory.ThetaSpecialise.exists_families
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:36:59.873833+00:00
-- url     : https://prove2.me/submissions/9ac1b1cd-df39-4a85-bd07-8334f79b24bf

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_a8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PowEqOneOfInjective
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkBaseChange
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PtEqOfProportional
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPhiRelSmul
import Definitions.hex_57.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecExpandsAtOfIntegralFamily
import Definitions.hex_2c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PhiSpecialises
import Definitions.hex_2b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThetaOfPowEqOne
import Definitions.hex_31.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntegralFamiliesSpanGenerateValuationRingsStatement
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUSpecialises
import Theorems.hex_a2.hex_b8.Thm_GlobalTheory_FamIntAt_exists_psi
import Theorems.hex_9e.hex_6e.Thm_GlobalTheory_FieldBaseChange_isExtension_famPull
import Theorems.hex_5c.hex_03.Thm_GlobalTheory_FieldBaseChange_secLin_iff
import Theorems.hex_88.hex_06.Thm_GlobalTheory_T_exists_integral_families_span_generate_valuationRings
import Theorems.hex_12.hex_03.Thm_GlobalTheory_ThetaSpecialise_PSec_pull_left
import Theorems.hex_98.hex_b1.Thm_GlobalTheory_ThetaSpecialise_eq_pullOver_of_secScal
import Theorems.hex_f8.hex_ec.Thm_GlobalTheory_ThetaSpecialise_exists_moveMap
import Theorems.hex_ba.hex_e3.Thm_GlobalTheory_ThetaSpecialise_exists_psi
import Theorems.hex_bc.hex_90.Thm_GlobalTheory_ThetaSpecialise_isPull_famPull
import Theorems.hex_8e.hex_4b.Thm_GlobalTheory_ThetaSpecialise_isPull_pullOver
import Theorems.hex_2d.hex_9b.Thm_GlobalTheory_ThetaSpecialise_psec_iff_of_isPull
import Theorems.hex_7c.hex_fa.Thm_GlobalTheory_ThetaSpecialise_secScal_one_iff
import Theorems.hex_51.hex_6c.Thm_GlobalTheory_ThetaSpecialise_sec_indep
import Theorems.hex_de.hex_28.Thm_GlobalTheory_phi_specialises
import Theorems.hex_04.hex_59.Thm_P2M_GlobalTheory_ExpGTrans_fam_B_pull_88ae84d64707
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaSpecialise
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange GlobalTheory.ThetaScalar GlobalTheory.ThetaBaseChange
set_option maxHeartbeats 1600000
namespace GlobalTheory.ThetaSpecialise
theorem _root_.solution (hL : Laws) (hT : DVR.TwistBaseChangeStatement) {R R' : Type} [CommRing R] [IsDomain R]
    [CommRing R'] [IsDomain R'] {I : Ideal R} {I' : Ideal R'} (hR : AdmBase R I) (φ : R →+* R') (D : DegData R I)
    (D' : DegData R' I') (hD : IsPullDeg φ D.toPre D'.toPre) {S : Type} [CommRing S] [IsDomain S] [ValuationRing S]
    (σ : R →+* S) {F : Type} [Field F] [Algebra (FractionRing R) F] (g : S →+* F) (hg : Function.Injective g)
    (ρ : TF (R := R) F ⟶ Over.mk (specOf σ)) (hρ : ρ.left = specOf g) {F' : Type} [Field F']
    [Algebra (FractionRing R') F'] (π : S →+* F') (hπl : IsLocalHom π)
    (hπ : ∀ r : R, π (σ r) = algebraMap (FractionRing R') F' (algebraMap R' (FractionRing R') (φ r)))
    (hτ' : specOf π ≫ specOf σ = (jFK (R := R') F' ≫ jK R') ≫ specOf φ)
    (k : ℕ) (hk : 1 ≤ k) (gp : GtPt D.toPre (Over.mk (specOf σ))) (p₀ : QkPt D.toPre F k) (p₁ : QkPt D'.toPre F' k)
    (h₁ : GtPt.IsPullF F ρ.left gp p₀.g) (h₂ : p₁.y = hD.xe.symm p₀.y)
    (h₃ : p₁.g.b.left ≫ (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf φ)) = specOf π ≫ gp.b.left)
    (h₄ : ∀ χ, PMaps hD.w (DegPre.gtφ D'.toPre F' p₁.g.b χ)
      (DegPre.gtφT D.toPre (Over.mk (specOf σ)) gp.b (hD.xe χ)) DegPre.gtε (p₁.g.s χ) (gp.s (hD.xe χ)) (specOf π)) :
    ∃ (n : ℕ) (F₀ : Fin n → Fam D.toPre (FractionRing R) k) (f : Fin n → ∀ α, D.toPre.SecB k α)
      (f' : Fin n → ∀ α, D'.toPre.SecB k α) (s : Fin n → Fam D.toPre F k) (s' : Fin n → Fam D'.toPre F' k)
      (c : Fin n → Fin n → S)
      (ν : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p₀.g.b) (DegPre.lineε k)))
      (ν' : LB.Gen (LB.LinComb D'.toPre.P.L (DegPre.lineφ D'.toPre F' p₁.g.b) (DegPre.lineε k))),
      ν.IsGen ∧ ν'.IsGen ∧
      (∀ i α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing R) α) (DegPre.famε k) ((F₀ i).s α)
        (D.toPre.famφB α) (DegPre.famε k) (f i α) (DegPre.prB D.toPre (FractionRing R)).left 1) ∧
      (∀ i x, PSec hD.w (D'.toPre.famφB x) (D.toPre.famφB (hD.xe x)) (DegPre.famε k)
        (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf φ)) (f' i x) (f i (hD.xe x))) ∧
      (∀ i α, IsPull (DegPre.prB D.toPre F).left ((s i).s α) (f i α)) ∧
      (∀ i α, IsPull (DegPre.prB D'.toPre F').left ((s' i).s α) (f' i α)) ∧
      Submodule.span F' (Set.range s') = ⊤ ∧
      ∀ i, PhiRel D.toPre F k p₀ ν (s i) (∑ l, g (c i l) • s l) ∧
        PhiRel D'.toPre F' k p₁ ν' (s' i) (∑ l, π (c i l) • s' l) := by
  have hG := hL.globalFns
  have hM := D.toPre.P.isLB
  obtain ⟨n, F₀, f, F₁, f', hf, hspan, hgen⟩ := GlobalTheory.T.exists_integral_families_span_generate_valuationRings hL.polBaseChange hG hT R R' I hR φ D D'.toPre hD k hk
  obtain ⟨Θ, hΘ₁, hΘ₂, -⟩ := exists_psi (pull_grp hD) (T := TF (R := R') F') (T₀ := Over.mk (specOf σ)) (specOf π) hτ'
  obtain ⟨ν, ν', hν, hν', hΦ⟩ := GlobalTheory.phi_specialises hG R R' I I' φ D D' hD S σ F g hg ρ hρ F' π hπl hπ Θ hΘ₁.w hΘ₂
    k hk gp p₀ p₁ h₁ h₂ h₃ h₄
  obtain ⟨πB, hπB⟩ : ∃ πB : (Over.mk (specOf σ) ⊗ D.toPre.P.A).left ⟶ Spec (CommRingCat.of S),
    πB = (fst (Over.mk (specOf σ)) D.toPre.P.A).left := ⟨_, rfl⟩
  have pb₀ : IsPullback (snd (Over.mk (specOf σ)) D.toPre.P.A).left πB D.toPre.P.A.hom
      (Spec.map (CommRingCat.ofHom σ)) := by rw [hπB]; exact (IsPullback.of_hasPullback _ _).flip
  have r₂ : (ρ ▷ D.toPre.P.A).left ≫ (snd (Over.mk (specOf σ)) D.toPre.P.A).left = (DegPre.prB D.toPre F).left := by
    rw [← Over.comp_left, whiskerRight_snd]
  have pb : IsPullback (ρ ▷ D.toPre.P.A).left (famBase D.toPre F) πB (Spec.map (CommRingCat.ofHom g)) := by
    refine IsPullback.of_right ?_ ?_ pb₀
    · have e : Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom σ) = (TF (R := R) F).hom :=
        (congrArg (· ≫ specOf σ) hρ).symm.trans (Over.w ρ)
      rw [r₂, e]
      exact (IsPullback.of_hasPullback _ _).flip
    · rw [hπB]
      exact (congrArg (fun q => q.left) (whiskerRight_fst ρ D.toPre.P.A)).trans
        (congrArg ((fst (TF (R := R) F) D.toPre.P.A).left ≫ ·) hρ)
  have : Flat πB := by
    have := D.toPre.P.isAb.smooth
    exact MorphismProperty.of_isPullback (P := @Flat) pb₀ inferInstance
  have c₁ : ∀ α κ, DegPre.famφ D.toPre F α κ = (ρ ▷ D.toPre.P.A).left ≫
      (snd (Over.mk (specOf σ)) D.toPre.P.A).left ≫ D.toPre.famφB α κ := fun α κ => by
    rw [← Category.assoc, r₂, famφ_prB]
  have c₂ : ∀ x κ, DegPre.famφ D'.toPre F' x κ ≫ (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf φ)) =
      Θ ≫ (snd (Over.mk (specOf σ)) D.toPre.P.A).left ≫ D.toPre.famφB (hD.xe x) κ := fun x κ => by
    rw [← Category.assoc Θ, hΘ₂, famφ_prB, Category.assoc, ExpGTrans.famφB_pull hD x κ]
    exact (Category.assoc _ _ _).symm
  let s : Fin n → Fam D.toPre F k := fun i => famPull D.toPre (FractionRing R) F hG k (F₀ i)
  let s' : Fin n → Fam D'.toPre F' k := fun i => famPull D'.toPre (FractionRing R') F' hG k (F₁ i)
  have hs : ∀ i α, IsPull (DegPre.prB D.toPre F).left ((s i).s α) (f i α) := fun i α =>
    isPull_famPull D.toPre F hG (F₀ i) α (f i α) ((hf i).1 α)
  have hs' : ∀ i α, IsPull (DegPre.prB D'.toPre F').left ((s' i).s α) (f' i α) := fun i α =>
    isPull_famPull D'.toPre F' hG (F₁ i) α (f' i α) ((hf i).2.1 α)
  obtain ⟨b, hb⟩ : ∃ b : Fin n → ∀ α, SecOver πB (LB.LinComb D.toPre.P.L
      (fun κ => (snd (Over.mk (specOf σ)) D.toPre.P.A).left ≫ D.toPre.famφB α κ) (DegPre.famε k)),
      ∀ i α, IsPull (snd (Over.mk (specOf σ)) D.toPre.P.A).left (b i α) (f i α) :=
    ⟨fun i α => pullOver D.toPre.P.L _ pb₀.w (fun _ => rfl) (f i α), fun i α => isPull_pullOver _ _ _⟩
  have b₁ : ∀ i α, GeneratorPullback.SecScal D.toPre.P.L _ _ ((s i).s α) _ _ (b i α) (ρ ▷ D.toPre.P.A).left 1 := fun i α =>
    (secScal_one_iff hM).2 fun y J hJ => by
      rw [(hb i α).sval _ hJ, (hs i α).sval _ hJ, Category.assoc, r₂]
  have b₂ : ∀ i x, PSec hD.w (DegPre.famφ D'.toPre F' x) _ (DegPre.famε k) Θ ((s' i).s x) (b i (hD.xe x)) :=
    fun i x => (psec_iff_of_isPull (c₂ x) (hb i (hD.xe x)) hΘ₂).2 (PSec.pull_left ((hf i).2.2 x) (hs' i x))
  choose s₂ s₂' b₀ q₁ q₂ q₃ q₄ using fun i => hΦ (s i) (s' i) (b i) (b₁ i) (b₂ i)
  choose c hc using fun i => hgen S σ F g hg ρ hρ F' π hπl hπ (s₂ i) ⟨b₀ i, q₃ i⟩
  let b' : Fin n → ∀ α, SecOver πB (LB.LinComb D.toPre.P.L
      (fun κ => (snd (Over.mk (specOf σ)) D.toPre.P.A).left ≫ D.toPre.famφB α κ) (DegPre.famε k)) := b₀
  have hc' : ∀ i α, famProj D.toPre F k α (s₂ i) = ∑ l, g (c i l) • famProj D.toPre F k α (s l) := fun i α =>
    (secLin_iff (π' := famBase D.toPre F) hM (famProj D.toPre F k α (s₂ i)) (fun l => f l α) _ (fun l => g (c i l))
      (fun l => famProj D.toPre F k α (s l)) (fun l y J hJ => (hs l α).sval _ hJ)).1 (hc i α)
  have e₁ : ∀ i, s₂ i = ∑ l, g (c i l) • s l := fun i => fam_ext fun α j => congrArg (fun q => LB.Sec.f q j)
    ((hc' i α).trans (by simp only [map_sum, map_smul]) : famProj D.toPre F k α (s₂ i) =
      famProj D.toPre F k α (∑ l, g (c i l) • s l))
  have e₂ : ∀ i α, b' i α = ∑ l, c i l • b l α := fun i α => by
    refine sub_eq_zero.1 (sec_indep pb (DegPre.famε k) (c₁ α) (n := 1) (fun _ => 1) (fun a ha i => ?_)
      (fun _ => b' i α - ∑ l, c i l • b l α) ?_ 0)
    · rw [Fin.sum_univ_one, _root_.mul_one] at ha
      rw [Subsingleton.elim i 0]; exact hg (ha.trans (map_zero _).symm)
    · rw [Fin.sum_univ_one, one_smul, map_sub, map_sum, sub_eq_zero]
      refine (eq_pullOver_of_secScal hM pb.w (c₁ α) (q₃ i α)).trans
        ((hc' i α).trans (Finset.sum_congr rfl fun l _ => ?_))
      rw [map_smulₛₗ]
      exact congrArg (fun q : FamTerm D.toPre F k α => g (c i l) • q)
        (eq_pullOver_of_secScal hM pb.w (c₁ α) (b₁ l α)).symm
  have e₃ : ∀ i, s₂' i = ∑ l, π (c i l) • s' l := fun i => fam_ext fun x j => by
    obtain ⟨mv, hmv⟩ := exists_moveMap (π := πB) (π' := famBase D'.toPre F') (fS := π) (ε := DegPre.famε k) hM
      D'.toPre.P.isLB hD.w_gen (c₂ x) (by rw [hπB]; exact hΘ₁.w)
    refine congrArg (fun q => LB.Sec.f q j) (?_ : famProj D'.toPre F' k x (s₂' i) =
      famProj D'.toPre F' k x (∑ l, π (c i l) • s' l))
    refine ((hmv _ _).1 (q₄ i x)).symm.trans ((congrArg mv (e₂ i (hD.xe x))).trans ?_)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smulₛₗ, map_smul, (hmv _ _).1 (b₂ l x)]
    rfl
  refine ⟨n, F₀, f, f', s, s', c, ν, ν', hν, hν', fun i => (hf i).1, fun i => (hf i).2.2, hs, hs', ?_,
    fun i => ⟨e₁ i ▸ q₁ i, e₃ i ▸ q₂ i⟩⟩
  refine eq_top_iff.2 ((isExtension_famPull D'.toPre (FractionRing R') F' hG hk).span.ge.trans
    (Submodule.span_le.2 ?_))
  rintro _ ⟨v, rfl⟩
  have hv : v ∈ Submodule.span (FractionRing R') (Set.range F₁) := hspan ▸ Submodule.mem_top
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv
  rw [map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.ThetaSpecialise
