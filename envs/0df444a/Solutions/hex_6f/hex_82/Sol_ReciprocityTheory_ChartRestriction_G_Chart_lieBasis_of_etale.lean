-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Chart.lieBasis_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:26:05.026477+00:00
-- url     : https://prove2.me/submissions/80ca474d-00b1-4cca-b637-60e8e538b7cb

import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Theorems.hex_b2.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_Chart_etale_exists
import Theorems.hex_60.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_Chart_etale_ext
import Theorems.hex_bc.hex_f4.Thm_ReciprocityTheory_ChartRestriction_G_Chart_fstD_comp_rD
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_8f.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetAug_comp_qD
import Theorems.hex_f2.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_nil
import Theorems.hex_5d.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_Chart_restrictDiag_comp_incl_fst
import Theorems.hex_06.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_restrictDiag_comp_incl_snd
import Theorems.hex_7a.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_Chart_scaleD_one
import Theorems.hex_f0.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Chart_snd_rD_add
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_f5.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_scaleD_zero
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
set_option maxHeartbeats 1000000
namespace ReciprocityTheory.ChartRestriction.G.Chart
theorem _root_.solution {S : Type} [CommRing S] [Algebra R S] {n : ℕ} [Algebra (MvPolynomial (Fin n) R) S]
    [IsScalarTower R (MvPolynomial (Fin n) R) S] [Algebra.FormallyEtale (MvPolynomial (Fin n) R) S] (ε' : S →ₐ[R] R)
    (y₀ : sp (R₀ := R) S ⟶ G) (h₀ : spMap ε' ≫ y₀ = 1)
    (locExt : ∀ φ₁ φ₂ : S →ₐ[R] DualNumber R, spMap φ₁ ≫ y₀ = spMap φ₂ ≫ y₀ → φ₁ = φ₂)
    (up : ∀ {A : Type} [CommRing A] [Algebra R A] (aug : A →ₐ[R] R), IsNilpotent (RingHom.ker aug) →
      ∀ y : sp (R₀ := R) A ⟶ G, spMap aug ≫ y = 1 → ∃ ψ : S →ₐ[R] A, aug.comp ψ = ε' ∧ y = spMap ψ ≫ y₀) :
    ∃ v : Fin n → (Geo.Tor.epsR R ⟶ G), Geo.Tor.IsLieBasis v := by
  classical
  have nD : IsNilpotent (RingHom.ker (fstD R)) := ⟨2, by
    rw [Ideal.zero_eq_bot, ← le_bot_iff, pow_two, Ideal.mul_le]
    intro a ha b hb
    rw [Ideal.mem_bot, show a = TrivSqZeroExt.inr a.snd from TrivSqZeroExt.ext ha rfl,
      show b = TrivSqZeroExt.inr b.snd from TrivSqZeroExt.ext hb rfl, TrivSqZeroExt.inr_mul_inr]⟩
  let Co : (sp (R₀ := R) (DualNumber R) ⟶ G) → (Fin n → R) → Prop := fun w c =>
    ∃ ψ : S →ₐ[R] DualNumber R, (fstD R).comp ψ = ε' ∧ w = spMap ψ ≫ y₀ ∧ ∀ j, (ψ (sX R j)).snd = c j
  have tan : ∀ {w c}, Co w c → IsTan w := fun ⟨ψ, h, e, _⟩ => by
    rw [IsTan, e, ← Category.assoc, spMap_comp, h, h₀]
  have fn : ∀ {w c c'}, Co w c → Co w c' → c = c' := fun ⟨ψ, _, e, h⟩ ⟨ψ', _, e', h'⟩ => funext fun j => by
    rw [← h j, ← h' j, locExt ψ ψ' (e.symm.trans e')]
  have inj : ∀ {w w' c}, Co w c → Co w' c → w = w' := fun ⟨ψ, a, e, h⟩ ⟨ψ', a', e', h'⟩ => by
    rw [e, e', etale_ext (n := n) ε' (fstD R) nD ψ ψ' a a' fun j => TrivSqZeroExt.ext
      ((AlgHom.congr_fun a _).trans (AlgHom.congr_fun a' _).symm) ((h j).trans (h' j).symm)]
  have ex : ∀ {w}, IsTan w → ∃ c, Co w c := fun hw => let ⟨ψ, a, e⟩ := up (fstD R) nD _ hw; ⟨_, ψ, a, e, fun _ => rfl⟩
  have sj : ∀ c, ∃ w, Co w c := fun c => by
    obtain ⟨ψ, a, h⟩ := etale_exists (n := n) ε' (fstD R) nD (fun j => TrivSqZeroExt.inl (ε' (sX R j)) + TrivSqZeroExt.inr (c j))
      fun j => by simp [fstD]
    exact ⟨_, ψ, a, rfl, fun j => by rw [h j]; simp⟩
  have sc : ∀ {w c} (a : R), Co w c → Co (spMap (scaleD a) ≫ w) (a • c) := fun a ⟨ψ, h, e, k⟩ =>
    ⟨(scaleD a).comp ψ, AlgHom.ext fun b => (TrivSqZeroExt.fst_map _ _).trans (AlgHom.congr_fun h b),
      by rw [e, ← Category.assoc, spMap_comp], fun j => (TrivSqZeroExt.snd_map _ _).trans (congrArg (a * ·) (k j))⟩
  have ad : ∀ {w₁ w₂ c₁ c₂}, Co w₁ c₁ → Co w₂ c₂ → Co (w₁ * w₂) (c₁ + c₂) := fun {w₁ w₂ c₁ c₂} h₁ h₂ => by
    obtain ⟨ψ, a, e⟩ := up (jetAug R (Fin 2) 1) (ker_jetAug_nil (Fin 2) 1) ((spMap (qD 0) ≫ w₁) * (spMap (qD 1) ≫ w₂)) (by
      rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, spMap_comp, spMap_comp, jetAug_comp_qD, jetAug_comp_qD, tan h₁,
        tan h₂, _root_.mul_one])
    have r : ∀ l : R × R →ₗ[R] R, Co ((spMap (scaleD (l (1, 0))) ≫ w₁) * (spMap (scaleD (l (0, 1))) ≫ w₂))
        fun j => (rD l (ψ (sX R j))).snd := fun l =>
      ⟨(rD l).comp ψ, by rw [← AlgHom.comp_assoc, fstD_comp_rD, a], by
        rw [← spMap_comp, Category.assoc, ← e, MonObj.comp_mul, ← Category.assoc, ← Category.assoc, spMap_comp, spMap_comp,
          restrictDiag_comp_incl_fst, restrictDiag_comp_incl_snd], fun _ => rfl⟩
    have r₁ := r (LinearMap.fst R R R)
    have r₂ := r (LinearMap.snd R R R)
    have r₃ := r (LinearMap.fst R R R + LinearMap.snd R R R)
    simp only [LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, add_zero, zero_add, scaleD_one, spMap_id,
      Category.id_comp, spMap_scaleD_zero (tan h₁), spMap_scaleD_zero (tan h₂), _root_.mul_one, _root_.one_mul] at r₁ r₂ r₃
    rw [fn h₁ r₁, fn h₂ r₂]
    exact (show (fun j => (rD (LinearMap.fst R R R + LinearMap.snd R R R) (ψ (sX (n := n) R j))).snd) =
      (fun j => (rD (LinearMap.fst R R R) (ψ (sX (n := n) R j))).snd) + fun j => (rD (LinearMap.snd R R R) (ψ (sX (n := n) R j))).snd from
      funext fun j => snd_rD_add _) ▸ r₃
  choose v hv using fun i => sj (Pi.single i 1)
  have pr : ∀ {m} (a : Fin m → R) (u : Fin m → _) (c : Fin m → Fin n → R), (∀ i, Co (u i) (c i)) →
      Co (prodPts a u) (∑ i, a i • c i) := fun {m} => by
    induction m with
    | zero =>
      intro a u c _
      obtain ⟨w, hw⟩ := sj 0
      have := sc 0 hw
      rwa [spMap_scaleD_zero (tan hw), zero_smul] at this
    | succ m ih =>
      intro a u c h
      rw [prodPts, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
      exact ad (sc _ (h 0)) (ih _ _ _ fun i => h i.succ)
  have pv : ∀ a, Co (prodPts a v) a := fun a => by
    have := pr a v _ hv
    rwa [show ∑ i, a i • (Pi.single i 1 : Fin n → R) = a from funext fun j => by simp [Finset.sum_apply, Pi.single_apply]] at this
  refine ⟨v, fun i => (isTan_iff _).1 (tan (hv i)), fun w hw => ?_⟩
  obtain ⟨c, hc⟩ := ex ((isTan_iff _).2 hw)
  exact ⟨c, (isLieComb_iff _ _ _).2 (inj hc (pv c)), fun a ha => fn ((isLieComb_iff _ _ _).1 ha ▸ pv a) hc⟩
end ReciprocityTheory.ChartRestriction.G.Chart
