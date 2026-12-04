-- Prove2me | solution 1 for GlobalTheory.TraitBasis.existsUnique_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:08:32.778833+00:00
-- url     : https://prove2.me/submissions/bf4df289-98b9-414f-92c0-306231c0e671

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_89.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueCombOfIndependentSpecialFibre
import Definitions.hex_37.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisAlongOfIndependentFibres
import Theorems.hex_83.hex_00.Thm_GlobalTheory_TraitBasis_gs_eq_zero_of_notMem
import Theorems.hex_b3.hex_fe.Thm_GlobalTheory_TraitBasis_map_eq_zero_of_points
import Theorems.hex_a6.hex_d7.Thm_GlobalTheory_TraitBasis_exists_comb_of_independent
import Theorems.hex_c1.hex_4e.Thm_GlobalTheory_IndivisibleSection_gs_scal
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_16.hex_9a.Thm_GlobalTheory_existsUnique_comb_of_independent_special_fibre
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GenericSectionBasis
open GlobalTheory GlobalTheory.TraitBasis
namespace GlobalTheory.TraitBasis
theorem _root_.solution {X B Y A G : Scheme.{0}} {L : LB G} (hL : L.IsLB) (q : X ⟶ G) (π : X ⟶ B) (N : ℤ)
    {n : ℕ} (b : Fin n → LB.Sec (LB.LinComb L (fun _ : Fin 1 => q) (fun _ => N)))
    (H : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ B) (c : Fin n → K),
      (∀ (g : Sp K ⟶ X) j, g ≫ π = x → ∑ i, c i * valF g _ ((b i).f j) = 0) → c = 0)
    {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] {χ : Sp W ⟶ B} {p : Y ⟶ Sp W} [Flat p]
    {r : Y ⟶ X} (hp : IsPullback r p π χ) {a : A ⟶ Sp (FractionRing W)} {ρ : A ⟶ Y}
    (hρ : IsPullback ρ a p (Out.jK W)) {q' : Y ⟶ G} (hq : r ≫ q = q') {φ : A ⟶ G} (hφ : ρ ≫ q' = φ)
    (hb : HasBasis (LB.LinComb L (fun _ : Fin 1 => φ) (fun _ => N)) a n)
    (s : Fin n → LB.Sec (LB.LinComb L (fun _ : Fin 1 => q') (fun _ => N)))
    (hs : ∀ i (Z : Scheme.{0}) (u : Z ⟶ Y) (z : Z) j, u z ∈ LB.wchart L (fun _ : Fin 1 => q') j →
      gs u z (LB.wchart L (fun _ : Fin 1 => q') j) ((s i).f j) =
        gs (u ≫ r) z (LB.wchart L (fun _ : Fin 1 => q) j) ((b i).f j))
    (t : LB.Sec (LB.LinComb L (fun _ : Fin 1 => q') (fun _ => N))) : ∃! c : Fin n → W, IsComb p s c t := by
  subst hq hφ
  refine existsUnique_comb_of_independent_special_fibre W Y p _ (DVR.linComb_isLB L hL _ _) n s
    (fun c hc i => ?_) t ?_
  · let k := IsLocalRing.ResidueField W
    let κ : W →+* AlgebraicClosure k := (algebraMap k (AlgebraicClosure k)).comp (IsLocalRing.residue W)
    have hκ : ∀ w, κ w = 0 ↔ w ∈ IsLocalRing.maximalIdeal W := fun w =>
      (map_eq_zero_iff _ (algebraMap k (AlgebraicClosure k)).injective).trans (IsLocalRing.residue_eq_zero_iff w)
    refine (hκ _).1 (map_eq_zero_of_points π b (H _) hp κ c (fun g z j hg hz => ?_) i)
    have hz' : g z ∈ LB.wchart L (fun _ : Fin 1 => r ≫ q) j :=
      Set.mem_iInter.2 fun k => Set.mem_iInter.1 hz k
    have hcl : p (g z) = IsLocalRing.closedPoint W := by
      have e : p (g z) = spMap κ z := congrArg (fun u : Sp (AlgebraicClosure k) ⟶ Sp W => u z) hg
      rw [e]
      refine PrimeSpectrum.ext (Ideal.ext fun w => ?_)
      have e₂ : z = (⊥ : PrimeSpectrum (AlgebraicClosure k)) :=
        Subsingleton.elim (α := PrimeSpectrum (AlgebraicClosure k)) _ _
      subst e₂
      exact hκ w
    have e := gs_eq_zero_of_notMem g _ z hz' _ (hc j (g z) hz' hcl)
    refine Eq.trans ?_ ((gs_comb p s c g z j hz').symm.trans e)
    exact Finset.sum_congr rfl fun i _ => congrArg _ (hs i _ g z j hz').symm
  · choose s' hs' using fun i => exists_pull_gs (s i) ρ (fun _ : Fin 1 => ρ ≫ r ≫ q) (fun _ => rfl)
    obtain ⟨t', ht'⟩ := exists_pull_gs t ρ (fun _ : Fin 1 => ρ ≫ r ≫ q) (fun _ => rfl)
    obtain ⟨c, hc⟩ := exists_comb_of_independent hb s' (fun c hc => funext fun i => by
      let κ := algebraMap (FractionRing W) (AlgebraicClosure (FractionRing W))
      refine κ.injective ((map_eq_zero_of_points π b (H _) (hρ.paste_horiz hp) κ c
        (fun g z j hg hz => ?_) i).trans (map_zero κ).symm)
      have hz' : g z ∈ LB.wchart L (fun _ : Fin 1 => ρ ≫ r ≫ q) j :=
        Set.mem_iInter.2 fun k => Set.mem_iInter.1 hz k
      have hz₂ : (g ≫ ρ) z ∈ LB.wchart L (fun _ : Fin 1 => r ≫ q) j :=
        Set.mem_iInter.2 fun k => Set.mem_iInter.1 hz k
      have e := gs_comb a s' c g z j hz'
      rw [hc j] at e
      refine Eq.trans ?_ (e.symm.trans ((gs_eq g z _ hz' _).trans ((congrArg _ (map_zero _)).trans (map_zero _))))
      refine Finset.sum_congr rfl fun i _ => congrArg _ (Eq.symm ?_)
      exact (hs' i _ g z j hz').trans ((hs i _ (g ≫ ρ) z j hz₂).trans (by rw [Category.assoc]; rfl))) t'
    obtain ⟨⟨w, hw⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors W) c
    choose d hd using hd
    refine ⟨w, d, nonZeroDivisors.ne_zero hw, fun j => ?_⟩
    have : IsDominant (Out.jK W) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (((RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective W (FractionRing W))).le.trans bot_le)⟩
    have := IsSchemeTheoreticallyDominant.of_isDominant (Out.jK W)
    have : IsSchemeTheoreticallyDominant ρ := IsSchemeTheoreticallyDominant.of_isPullback hρ.flip
    have : QuasiCompact ρ := MorphismProperty.of_isPullback (P := @QuasiCompact) hρ.flip inferInstance
    refine ρ.app_injective _ (fn_ext fun y hy => ?_)
    refine (gs_pull (𝟙 _) ρ y _ hy _).trans (Eq.trans ?_ (gs_pull (𝟙 _) ρ y _ hy _).symm)
    have hy' : (𝟙 A : A ⟶ A) y ∈ LB.wchart L (fun _ : Fin 1 => ρ ≫ r ≫ q) j :=
      Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy k
    have cc : ∀ v : W, cst ((𝟙 A ≫ ρ) ≫ p) y v = cst (𝟙 A ≫ a) y (algebraMap W (FractionRing W) v) := fun v => by
      rw [Category.assoc, hρ.w, ← Category.assoc]
      exact cst_comp _ _ y v
    refine Eq.trans ?_ (gs_comb p s d (𝟙 A ≫ ρ) y j hy).symm
    refine (gs_mul (𝟙 A ≫ ρ) y _ hy _ _).trans ?_
    refine (congrArg₂ (· * ·) (GlobalTheory.IndivisibleSection.gs_scal p (𝟙 A ≫ ρ) y _ hy w)
      ((ht' _ (𝟙 A) y j hy').symm.trans ((congrArg (gs (𝟙 A) y _) (hc j)).trans
        (gs_comb a s' c (𝟙 A) y j hy')))).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cc, cc, hd i, Algebra.smul_def, H1.cst_mul, _root_.mul_assoc]
    exact congrArg (fun v => _ * (_ * v)) (hs' i _ (𝟙 A) y j hy')
end GlobalTheory.TraitBasis
