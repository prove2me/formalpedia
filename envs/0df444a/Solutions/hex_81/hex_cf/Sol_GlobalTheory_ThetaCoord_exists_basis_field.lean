-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.exists_basis_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:15:58.220711+00:00
-- url     : https://prove2.me/submissions/0f1a66f5-bbc7-43e1-a990-67baf62c5237

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Theorems.hex_37.hex_d5.Thm_GlobalTheory_ThetaCoord_relation
import Theorems.hex_7c.hex_e0.Thm_GlobalTheory_ThetaCoord_levelPoint_eq_lab
import Theorems.hex_db.hex_8f.Thm_GlobalTheory_ThetaCoord_levelBasis_pow
import Theorems.hex_81.hex_46.Thm_GlobalTheory_ThetaCoord_weilIs_levelBasis
import Theorems.hex_d6.hex_1b.Thm_GlobalTheory_ThetaCoord_pow_eq_one_iff
import Theorems.hex_8f.hex_52.Thm_GlobalTheory_ThetaCoord_span_eq_top
import Theorems.hex_fc.hex_70.Thm_GlobalTheory_ThetaCoord_exists_basis_of_relation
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution (hLaw : Laws) {g m r N N' : ℕ} (hN : N = m ^ 2) (hN' : N' = r * m) {K : Type} [Field K]
    [IsAlgClosed K] (ho : Odd N') (hK : (N' : K) ≠ 0) (hm : 0 < m) {P : PolAV (Spec (CommRingCat.of K))} (hg : P.g = g)
    {ze : Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)ˣ} (lev : Level P (N' ^ 2) ze) {th t}
    (hth : IsGenSec P.A P.L 1 th) (ht : IsThetaFamily P N m (fun a => levelPoint lev hg a ^ r ^ 2) th t) :
    Submodule.span Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤) (Set.range fun a => SecM.ofSec P.A (t a)) = ⊤ ∧
    ∃ B : Module.Basis (Fin (2 * g) → Fin m) Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)
        (SecM P.A P.L N (baseOver (Spec (CommRingCat.of K)))),
      (∀ e, B e = SecM.ofSec P.A (t fun i => (e i : ℕ))) ∧
      ∀ a, SecM.ofSec P.A (t a) =
        (ze ^ thetaRelExp (M := N' ^ 2) m r (fun i => ((a i).val % m : ℕ)) (fun i => ((a i).val / m : ℕ)))⁻¹ •
          B fun i => ⟨(a i).val % m, Nat.mod_lt _ hm⟩ := by
  have e : N' ^ 2 = N * r ^ 2 := by rw [hN, hN']; ring
  have : NeZero (N' ^ 2) := ⟨ho.pow.pos.ne'⟩
  have hmK : (m : K) ≠ 0 := fun h => hK (by rw [hN', Nat.cast_mul, h, mul_zero])
  have hNK : (N : K) ≠ 0 := by rw [hN, Nat.cast_pow]; exact pow_ne_zero _ hmK
  have hu : IsUnit (N' : Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)) := by
    have := (IsUnit.mk0 _ hK).map (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
    rwa [map_natCast] at this
  have sp := span_eq_top hLaw P hN hNK (fun y hy => (pow_eq_one_iff e lev hg y).1 hy) hth ht
  rw [levelPoint_eq_lab] at ht
  have rl := relation hLaw.globalFns hLaw.weil P hN hN' ho hu (levelBasis_pow lev hg) (ze := ze) lev.prim.pow_eq_one
    (weilIs_levelBasis lev hg) ht
  have rk : Module.finrank Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)
      (SecM P.A P.L N (baseOver (Spec (CommRingCat.of K)))) = m ^ (2 * g) :=
    (hLaw.globalSectionsRank K P N (by rw [hN]; exact pow_pos hm 2)).trans (by rw [hN, hg, ← pow_mul])
  exact ⟨sp, exists_basis_of_relation hm (fun a b => ze ^ thetaRelExp m r a b) (fun a => SecM.ofSec P.A (t a)) rl sp rk⟩
end GlobalTheory.ThetaCoord
