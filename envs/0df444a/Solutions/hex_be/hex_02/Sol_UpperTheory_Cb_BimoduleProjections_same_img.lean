-- Prove2me | solution 1 for UpperTheory.Cb.BimoduleProjections.same_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:17:26.424881+00:00
-- url     : https://prove2.me/submissions/2bd7e413-02d8-4a36-a7c2-b65ab9156524

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_c4.hex_1a.Thm_UpperTheory_Cb_BimoduleProjections_Same_symm
import Theorems.hex_6f.hex_f3.Thm_UpperTheory_Cb_BimoduleProjections_Same_trans
import Theorems.hex_ac.hex_9f.Thm_UpperTheory_Cb_BimoduleProjections_bm_fst
import Theorems.hex_2e.hex_ba.Thm_UpperTheory_Cb_BimoduleProjections_bm_snd
import Theorems.hex_a1.hex_fe.Thm_UpperTheory_Cb_BimoduleProjections_fib_fst
import Theorems.hex_c0.hex_dc.Thm_UpperTheory_Cb_BimoduleProjections_fib_snd
import Theorems.hex_c5.hex_32.Thm_UpperTheory_Cb_BimoduleProjections_same_alg
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


attribute [reassoc] UpperTheory.Cb.BimoduleProjections.bm_fst
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.bm_snd
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.fib_fst
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.fib_snd

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections
namespace UpperTheory.Cb.BimoduleProjections
theorem _root_.solution (h2 : E2) (h3 : E3) {q : ℕ} [NeZero q] {i : ℤ} {B Y0 Y1 : Scheme.{0}} (p : Y0 ⟶ B) (g : Y1 ⟶ Y0)
    (V : B.Opens) (hp : SmP p V) (hg : SmP (g ≫ p) V) {L L' : Type} [Field L] [IsAlgClosed L] [Field L']
    [IsAlgClosed L'] (hq : IsUnit (q : L)) (hq' : IsUnit (q : L')) (x : Sp L ⟶ B) (x' : Sp L' ⟶ B)
    (hx : Set.range x ⊆ V) (hx' : Set.range x' ⊆ V) (u : Sp L) (u' : Sp L') (e : x u = x' u') :
    Same q i p g x x' := by
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback u u' e
  let W := pullback x x'
  let M := AlgebraicClosure (W.residueField z)
  let w : Sp M ⟶ W := Spec.map (CommRingCat.ofHom (algebraMap (W.residueField z) M)) ≫ W.fromSpecResidueField z
  let φ : CommRingCat.of L ⟶ CommRingCat.of M := Spec.preimage (w ≫ pullback.fst x x')
  let φ' : CommRingCat.of L' ⟶ CommRingCat.of M := Spec.preimage (w ≫ pullback.snd x x')
  have a1 : Spec.map (CommRingCat.ofHom φ.hom) = w ≫ pullback.fst x x' := Spec.map_preimage _
  have a2 : Spec.map (CommRingCat.ofHom φ'.hom) = w ≫ pullback.snd x x' := Spec.map_preimage _
  have s1 := same_alg h2 h3 p g V hp hg hq x hx (i := i) φ.hom
  have s2 := same_alg h2 h3 p g V hp hg hq' x' hx' (i := i) φ'.hom
  have e' : Spec.map (CommRingCat.ofHom φ.hom) ≫ x = Spec.map (CommRingCat.ofHom φ'.hom) ≫ x' := by
    rw [a1, a2]
    simp only [Category.assoc, pullback.condition]
  rw [e'] at s1
  exact s1.trans s2.symm
end UpperTheory.Cb.BimoduleProjections
