-- Prove2me | solution 1 for GlobalTheory.thetaGrp_act_iterate_eq_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:25.235482+00:00
-- url     : https://prove2.me/submissions/47c54e99-c500-4457-a4b0-5d246fddcfee

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
import Theorems.hex_21.hex_22.Thm_GlobalTheory_ThetaPowOrder_translT_one
import Theorems.hex_4b.hex_f0.Thm_GlobalTheory_ThetaPowOrder_val_powGen
import Theorems.hex_df.hex_21.Thm_GlobalTheory_ThetaPowOrder_iter_sval
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaPowOrder
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
private theorem mem_wchart_of_good {X Y : Scheme.{0}} (L : LB X) {K : Type} [Fintype K] (φ : K → (Y ⟶ X))
    {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) {J : (Z ⟶ X) → L.ι} (hJ : Good L z J) :
    r z ∈ L.wchart φ (fun k => J (r ≫ φ k)) := by
  unfold LB.wchart
  simp only [TopologicalSpace.Opens.mem_mk, Set.mem_iInter, Set.mem_preimage]
  intro k
  simpa using hJ (r ≫ φ k)
private theorem germ_presheaf_map_eq_germ {X : Scheme.{0}} {U V : X.Opens} (i : U ⟶ V) (x : X) (hx : x ∈ U) (s : Γ(X, V)) :
    (X.presheaf.germ U x hx).hom ((X.presheaf.map i.op).hom s) = (X.presheaf.germ V x (i.le hx)).hom s :=
  TopCat.Presheaf.germ_res_apply _ i x hx s
private theorem sval_lPow_eq_of_index_eq {L : LB A.left} {k : ℤ} {T : Over S} (s : LB.Sec (LPow A L k T)) {Z : Scheme.{0}}
    (p : Z ⟶ (T ⊗ A).left) (z : Z) (J : (Z ⟶ A.left) → L.ι) (c : L.ι) (hc : J (p ≫ (snd T A).left) = c) :
    sval (L := L) s p z J = gs p z (L.wchart (fun _ : Fin 1 => (snd T A).left) (fun _ => c)) (s.f (fun _ => c)) := by
  subst hc
  rfl
variable {A}
private theorem germ_unit_eq_one_of_map_eq_one {X : Scheme.{0}} {V W : X.Opens} (i : V ⟶ W) (x : X) (hxV : x ∈ V) (hxW : x ∈ W)
    (u : (Γ(X, W))ˣ) (h : Units.map (X.presheaf.map i.op).hom.toMonoidHom u = 1) :
    (X.presheaf.germ W x hxW).hom (u : Γ(X, W)) = 1 := by
  have h2 := congrArg (fun v : (Γ(X, V))ˣ => (X.presheaf.germ V x hxV).hom (v : Γ(X, V))) h
  simp only [Units.coe_map, Units.val_one, map_one] at h2
  rw [← h2]
  exact (germ_presheaf_map_eq_germ i x hxV _).symm
end GlobalTheory.ThetaPowOrder
namespace GlobalTheory
end GlobalTheory
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ThetaPowOrder
namespace GlobalTheory
theorem _root_.solution : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (L : LB A.left), L.IsLB → ∀ (k : ℤ) (T : Over S) (θ : ThetaGrp A L k T) (n : ℕ), θ.pt ^ n = 1 → LB.Gen.Corr L _ _ _ _ (Out.powGen A L k θ n) (LB.oneGen L) → ∀ t : Fin (n + 1) → LB.Sec (LPow A L k T), (∀ i : Fin n, IsActOf A L k θ (t i.castSucc) (t i.succ)) → ∀ j, (t (Fin.last n)).f j = (t 0).f j := by
  intro S A _ _ L hL k T θ n hn hc t ht j
  obtain ⟨c, rfl⟩ : ∃ c, j = fun _ => c := ⟨j 0, funext fun i => by fin_cases i; rfl⟩
  apply TopCat.Presheaf.section_ext (T ⊗ A).left.sheaf
  intro x hx
  classical
  have hcov : ∀ ψ : (T ⊗ A).left ⟶ A.left, ∃ i, ψ x ∈ L.U i := by
    intro ψ
    have h1 : ψ x ∈ (⨆ i, L.U i) := by
      rw [hL.cover]
      trivial
    exact TopologicalSpace.Opens.mem_iSup.mp h1
  let J : ((T ⊗ A).left ⟶ A.left) → L.ι := fun ψ => if ψ = (snd T A).left then c else (hcov ψ).choose
  have hJ : Good L x J := by
    intro ψ
    by_cases hψ : ψ = (snd T A).left
    · have hx' : x ∈ L.wchart (fun _ : Fin 1 => (snd T A).left) (fun _ => c) := hx
      unfold LB.wchart at hx'
      simp only [TopologicalSpace.Opens.mem_mk, Set.mem_iInter, Set.mem_preimage] at hx'
      simp only [J, hψ, if_true]
      exact hx' 0
    · simp only [J, hψ, if_false]
      exact (hcov ψ).choose_spec
  have hJc : J (𝟙 _ ≫ (snd T A).left) = c := by
    simp [J]
  have hit := iter_sval t ht x hJ n (Nat.lt_succ_self n) (𝟙 _)
  rw [← val_powGen θ n (𝟙 _) x hJ, hn, translT_one, Over.id_left, Category.comp_id] at hit
  have hv : val (L := L) (Out.powGen A L k θ n) (𝟙 _) x J = 1 := by
    have hm := mem_wchart_of_good L (powφ A θ.pt n) (𝟙 _) x hJ
    have hcc := hc (fun kk => J (𝟙 _ ≫ powφ A θ.pt n kk)) (fun e => e.elim)
      (fun k₁ k₂ h => by simp only [h]) (fun k₁ => k₁.elim) (fun _ e => e.elim)
    unfold val gm
    simp only [hm, ↓reduceDIte]
    apply Units.ext
    unfold LB.oneGen at hcc
    erw [map_one] at hcc
    exact germ_unit_eq_one_of_map_eq_one _ x (by exact ⟨hm, by simp [LB.wchart]⟩) hm _ hcc
  rw [hv, Units.val_one, _root_.one_mul] at hit
  rw [sval_lPow_eq_of_index_eq A (t ⟨n, _⟩) (𝟙 _) x J c hJc, sval_lPow_eq_of_index_eq A (t 0) (𝟙 _) x J c hJc] at hit
  unfold gs at hit
  have hx2 : (𝟙 (T ⊗ A).left) x ∈ L.wchart (fun _ : Fin 1 => (snd T A).left) (fun _ => c) := hx
  simp only [hx2, ↓reduceDIte] at hit
  exact hit
end GlobalTheory
