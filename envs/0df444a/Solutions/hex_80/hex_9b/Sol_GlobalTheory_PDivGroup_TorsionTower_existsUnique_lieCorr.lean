-- Prove2me | solution 1 for GlobalTheory.PDivGroup.TorsionTower.existsUnique_lieCorr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:14:03.580456+00:00
-- url     : https://prove2.me/submissions/a4e4fb4e-90c6-47cc-a7ad-8accffac0345

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Theorems.hex_41.hex_90.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_unique_left
import Theorems.hex_58.hex_8c.Thm_GlobalTheory_PDivGroup_TorsionTower_tanDer_succ
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent OAct IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open ReciprocityTheory.ChartRestriction.G.Semi (Gm)
open GlobalTheory.DeRham (spOver spOver_comp GrpMor)
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} {O O' O'' : Type} [CommRing O] [CommRing O'] [CommRing O'']
open GlobalTheory.PDivGroup.TorsionTower
variable {G H K : PDivGroup p O} {A A₁ A₂ : Over (Sp O)} [GrpObj A] [GrpObj A₁] [GrpObj A₂]
variable (t : G.TorsionTower A) (t₁ : H.TorsionTower A₁)
variable {v v' : epsR O ⟶ A}
variable {t} {x x' : G.Lie}
variable (t)
namespace GlobalTheory.PDivGroup.TorsionTower
theorem _root_.solution [IsAdicComplete (Ideal.span {(p : O)}) O] (hv : IsTangent v) :
    ∃! x : G.Lie, t.LieCorr x v := by
  have hm : ∀ (n : ℕ) (a b : O), a ≡ b [SMOD (Ideal.span {(p : O)} ^ n • ⊤ : Submodule O O)] ↔
      (Ideal.Quotient.mk _ a : ModPow p O n) = Ideal.Quotient.mk _ b := fun n a b => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.Quotient.eq]
  have ex : ∀ w : G.omega, ∃ L : O, ∀ n, Ideal.Quotient.mk _ L = t.tanDer hv n (w.1 n) := fun w => by
    choose c hc using fun n => Ideal.Quotient.mk_surjective (t.tanDer hv n (w.1 n))
    have h1 : ∀ n, c n ≡ c (n + 1) [SMOD (Ideal.span {(p : O)} ^ n • ⊤ : Submodule O O)] :=
      fun n => (hm n _ _).2 <| by rw [hc, t.tanDer_succ hv n _ _ (hc (n + 1)), w.2 n]
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : O)}) c fun {m n} hmn => by
      induction n, hmn using Nat.le_induction with
      | base => rfl
      | succ n hmn ih =>
        exact ih.trans ((h1 n).mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn)))
    exact ⟨L, fun n => ((hm n _ _).1 (hL n)).symm.trans (hc n)⟩
  choose L hL using ex
  have hu : ∀ a b : O, (∀ n, (Ideal.Quotient.mk _ a : ModPow p O n) = Ideal.Quotient.mk _ b) →
      a = b := fun a b h => sub_eq_zero.1 <| IsHausdorff.haus' (I := Ideal.span {(p : O)}) _
        fun n => SModEq.zero.2 (SModEq.sub_mem.1 ((hm n a b).2 (h n)))
  let x : G.Lie :=
    { toFun := L
      map_add' := fun w w' => hu _ _ fun n => by rw [map_add, hL, hL, hL, ← map_add]; rfl
      map_smul' := fun c w => hu _ _ fun n => by
        rw [RingHom.id_apply, smul_eq_mul, _root_.map_mul, hL, hL]
        exact (map_smul (t.tanDer hv n) c (w.1 n)).trans (Algebra.smul_def _ _) }
  have hx := (t.lieCorr_iff hv x).2 fun n w => hL w n
  exact ⟨x, hx, fun _ h => h.unique_left hx⟩
end GlobalTheory.PDivGroup.TorsionTower
