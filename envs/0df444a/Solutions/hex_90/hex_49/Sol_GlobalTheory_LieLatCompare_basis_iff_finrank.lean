-- Prove2me | solution 1 for GlobalTheory.LieLatCompare.basis_iff_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:26:31.433475+00:00
-- url     : https://prove2.me/submissions/2222c8b4-5be9-41f5-a7f4-9c78c82f6117

import Mathlib
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LieLatCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (OAct Host Datum SAB SABMap DetCond LieMult IsLieEigen epsPt epsScale Sp)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LieLatCompare
theorem _root_.solution {k A : Type} [Field k] [Group A] {n : ℕ} (T : (Fin n → k) → A) (hT : Function.Injective T)
    (ha : ∀ c c', T (c + c') = T c * T c') (W : Submodule k (Fin n → k)) {P : A → Prop} {Q : k → A → A → Prop}
    (hP : ∀ w, P w ↔ ∃ c ∈ W, w = T c) (hQ : ∀ d u c, Q d u (T c) ↔ u = T (d • c)) (N : ℕ) :
    (∃ v : Fin N → A, (∀ i, P (v i)) ∧ ∀ w, P w →
      ∃! d : Fin N → k, ∃ u : Fin N → A, (∀ i, Q (d i) (u i) (v i)) ∧ w = (List.ofFn u).prod) ↔
      Module.finrank k W = N := by
  let T' : Multiplicative (Fin n → k) →* A := MonoidHom.mk' (fun c => T c.toAdd) fun c c' => ha _ _
  have pr : ∀ c : Fin N → Fin n → k, (List.ofFn fun i => T (c i)).prod = T (∑ i, c i) := fun c => by
    have := map_list_prod T' (List.ofFn fun i => Multiplicative.ofAdd (c i))
    rw [List.map_ofFn, List.prod_ofFn, ← ofAdd_sum] at this
    exact this.symm
  have comb : ∀ (b : Fin N → W) (c : W) (d : Fin N → k),
      (∃ u : Fin N → A, (∀ i, Q (d i) (u i) (T (b i))) ∧ T c = (List.ofFn u).prod) ↔
        Fintype.linearCombination k b d = c := fun b c d => by
    simp only [hQ, ← funext_iff, exists_eq_left]
    rw [pr, hT.eq_iff, Subtype.ext_iff, Fintype.linearCombination_apply]
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul]
    exact eq_comm
  constructor
  · rintro ⟨v, hv, H⟩
    choose b hb hb' using fun i => (hP _).1 (hv i)
    obtain rfl : v = fun i => T (b i) := funext hb'
    rw [← (LinearEquiv.ofBijective (Fintype.linearCombination k fun i => (⟨b i, hb i⟩ : W))
      ((Function.bijective_iff_existsUnique _).2 fun c => (existsUnique_congr (comb (fun i => ⟨b i, hb i⟩) c)).1
        (H _ ((hP _).2 ⟨c, c.2, rfl⟩)))).finrank_eq, Module.finrank_fin_fun]
  · intro h
    let b := Module.finBasisOfFinrankEq _ _ h
    refine ⟨fun i => T (b i), fun i => (hP _).2 ⟨_, (b i).2, rfl⟩, fun w hw => ?_⟩
    obtain ⟨c, hc, rfl⟩ := (hP _).1 hw
    refine (existsUnique_congr (comb b ⟨c, hc⟩)).2 ((Function.bijective_iff_existsUnique _).1 ?_ _)
    convert b.equivFun.symm.bijective using 1
    ext r
    simp [Fintype.linearCombination_apply]
end GlobalTheory.LieLatCompare
