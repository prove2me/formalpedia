-- Prove2me | solution 1 for GroundTheory.ProfCoh.revCone_compactCup_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T00:53:13.659209+00:00
-- url     : https://prove2.me/submissions/6b3e46b0-090d-41c3-853f-4dfe759f1855

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
import Theorems.hex_69.hex_70.Thm_GroundTheory_ProfCoh_compactMkSucc_eq_iff
import Theorems.hex_a3.hex_da.Thm_GroundTheory_ProfCoh_revCone_f_compactMkSucc
import Theorems.hex_04.hex_28.Thm_GroundTheory_ProfCoh_revLC_cupPairingCochains
import Theorems.hex_24.hex_1f.Thm_GroundTheory_ProfCoh_braiding_comp_resPairingAlong
import Theorems.hex_04.hex_87.Thm_GroundTheory_ProfCoh_compactMkSucc_smul
import Theorems.hex_c2.hex_fd.Thm_GroundTheory_ProfCoh_neg_one_pow_succ_mul_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
set_option maxHeartbeats 1600000
namespace GroundTheory.ProfCoh
theorem _root_.solution (μ : A ⊗ B ⟶ C) {r s m : ℕ} (h : r + 1 + s = m + 1)
    (h' : s + (r + 1) = m + 1) (x : (cochainsComplex A).X (r + 1))
    (y : (piComplex fun v => cochainsComplex (Rep.res (φ v).toMonoidHom A)).X r)
    (z : (cochainsComplex B).X s) :
    ((revCone φ C (fun v => Rep.res (φ v).toMonoidHom C) (fun _ => 𝟙 _)).f (m + 1)).hom
        ((compactCupLeibnizRes φ μ).μ h
          (compactMkSucc φ A (fun v => Rep.res (φ v).toMonoidHom A) (fun _ => 𝟙 _) x y) z) =
      (-1 : k) ^ ((r + 1) * s) •
        (compactCupRightLeibnizRes φ ((β_ B A).hom ≫ μ)).μ h'
          (((revLC B).f s).hom z) (((revCone φ A (fun v => Rep.res (φ v).toMonoidHom A) (fun _ => 𝟙 _)).f (r + 1)).hom
            (compactMkSucc φ A (fun v => Rep.res (φ v).toMonoidHom A) (fun _ => 𝟙 _) x y)) := by
  obtain rfl : m = r + s := by omega
  have eL : (compactCupLeibnizRes φ μ).μ h (compactMkSucc φ A (fun v => Rep.res (φ v).toMonoidHom A) (fun _ => 𝟙 _) x y) z =
      compactMkSucc φ C (fun v => Rep.res (φ v).toMonoidHom C) (fun _ => 𝟙 _) (cupPairingCochains μ h x z)
        ((LeibnizPairing.pi fun v => cupLeibniz (resPairingAlong (φ v).toMonoidHom μ)).μ rfl y
          (((localRes φ B (fun v => Rep.res (φ v).toMonoidHom B) (fun _ => 𝟙 _)).f s).hom z)) :=
    rfl
  have eR : (compactCupRightLeibnizRes φ ((β_ B A).hom ≫ μ)).μ h' (((revLC B).f s).hom z)
        (compactMkSucc φ A (fun v => Rep.res (φ v).toMonoidHom A) (fun _ => 𝟙 _) (((revLC A).f (r + 1)).hom x)
          (((piMap fun v => revLC (Rep.res (φ v).toMonoidHom A)).f r).hom y)) =
      compactMkSucc φ C (fun v => Rep.res (φ v).toMonoidHom C) (fun _ => 𝟙 _)
        (cupPairingCochains ((β_ B A).hom ≫ μ) h' (((revLC B).f s).hom z) (((revLC A).f (r + 1)).hom x))
        ((-1 : k) ^ s • (LeibnizPairing.pi fun v =>
          cupLeibniz (resPairingAlong (φ v).toMonoidHom ((β_ B A).hom ≫ μ))).μ (Nat.add_comm s r)
          (((localRes φ B (fun v => Rep.res (φ v).toMonoidHom B) (fun _ => 𝟙 _)).f s).hom (((revLC B).f s).hom z))
          (((piMap fun v => revLC (Rep.res (φ v).toMonoidHom A)).f r).hom y)) :=
    rfl
  rw [eL, revCone_f_compactMkSucc, revCone_f_compactMkSucc, eR, compactMkSucc_smul, compactMkSucc_eq_iff]
  refine ⟨revLC_cupPairingCochains μ h h' x z, ?_⟩
  funext v
  have e := congrArg (fun F => (F.f s).hom z v) (localRes_comp_piMap_revLC φ B _ (fun _ => 𝟙 _))
  change ((revLC (Rep.res (φ v).toMonoidHom B)).f s).hom
      (((localRes φ B (fun v => Rep.res (φ v).toMonoidHom B) (fun _ => 𝟙 _)).f s).hom z v) =
    ((localRes φ B (fun v => Rep.res (φ v).toMonoidHom B) (fun _ => 𝟙 _)).f s).hom (((revLC B).f s).hom z) v at e
  have key := revLC_cupPairingCochains (resPairingAlong (φ v).toMonoidHom μ) (rfl : r + s = r + s)
    (Nat.add_comm s r) (y v)
    (((localRes φ B (fun v => Rep.res (φ v).toMonoidHom B) (fun _ => 𝟙 _)).f s).hom z v)
  rw [e, braiding_comp_resPairingAlong, ← neg_one_pow_succ_mul_mul r s, ← smul_smul] at key
  exact key
end GroundTheory.ProfCoh
