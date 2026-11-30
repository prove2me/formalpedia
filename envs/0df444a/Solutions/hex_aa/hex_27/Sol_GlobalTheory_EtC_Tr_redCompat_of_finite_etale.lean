-- Prove2me | solution 1 for GlobalTheory.EtC.Tr.redCompat_of_finite_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:19:47.67462+00:00
-- url     : https://prove2.me/submissions/16ca5c20-f12e-49a2-8ef3-6b67cb435504

import Mathlib
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsZeroFreeSchOfIsEmpty
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_06.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodSemilinear
import Definitions.hex_08.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RedCompatOfFiniteEtale
import Theorems.hex_18.hex_32.Thm_GlobalTheory_EtC_Tr_ev_chainMap
import Theorems.hex_b4.hex_28.Thm_GlobalTheory_EtC_Tr_key_free
import Theorems.hex_a8.hex_8d.Thm_GlobalTheory_EtC_CupSpec_ev_def
import Theorems.hex_62.hex_e9.Thm_GlobalTheory_EtC_ScalarExt_zmod_semilinear
import Theorems.hex_cf.hex_c6.Thm_GlobalTheory_EtC_SemiMap_image_exists
import Theorems.hex_ec.hex_75.Thm_GlobalTheory_EtC_SemiMap_op_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
open GlobalTheory.EtC.CupSpec
namespace GlobalTheory.EtC.Tr
theorem _root_.solution (l : ℕ) [Fact l.Prime] {Z X : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [Etale f]
    (hex : ∀ (R : Type) [CommRing R], ∃! t, IsTransfer R f t) (n i : ℤ) : RedCompat l f n i := by
  intro k x
  have hl : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  haveI : NeZero (l ^ (k + 1)) := ⟨pow_ne_zero _ hl⟩
  have hd : l ^ k ∣ l ^ (k + 1) := pow_dvd_pow l (Nat.le_succ k)
  obtain ⟨t0, ht0, -⟩ := hex (ZMod (l ^ (k + 1)))
  have htQ := transfer_spec (ZMod (l ^ (k + 1))) ⟨t0, ht0⟩
  obtain ⟨t1, ht1, hu1⟩ := hex (ZMod (l ^ k))
  have huniq : ∀ t, IsTransfer (ZMod (l ^ k)) f t → t = transfer (ZMod (l ^ k)) f := fun t ht =>
    (hu1 t ht).trans (hu1 _ (transfer_spec _ ⟨t1, ht1⟩)).symm
  obtain ⟨α, rfl⟩ := x.mk_surjective
  obtain ⟨β, hβ⟩ := (redMap (l ^ (k + 1)) (l ^ k) i).image_exists (sch.obj Z) n α
  have h1 : red (l ^ (k + 1)) (l ^ k) (sch.obj Z) n i (CohomologyClass.mk α) = CohomologyClass.mk β :=
    (redMap (l ^ (k + 1)) (l ^ k) i).op_spec _ n α β hβ
  rw [h1]
  have key := (redMap (l ^ (k + 1)) (l ^ k) i).op_spec (sch.obj X) n
    (zcomp (Cocycle.ofHom (chainMap _ (transfer _ f))) α (zero_add n))
    (zcomp (Cocycle.ofHom (chainMap _ (transfer _ f))) β (zero_add n)) (by
      intro p s h U y
      change ev ((Cochain.ofHom (chainMap _ (transfer _ f))).comp β.1 (zero_add n)) p s h U y =
        (redMap (l ^ (k + 1)) (l ^ k) i).app U s
          (ev ((Cochain.ofHom (chainMap _ (transfer _ f))).comp α.1 (zero_add n)) p s h U y)
      rw [ev_chainMap, ev_chainMap]
      exact key_free (ZMod.castHom hd (ZMod (l ^ k))) _ _
        (ScalarExt.semiHom (redMap (l ^ (k + 1)) (l ^ k) i) (ScalarExt.zmod_semilinear hd _) s)
        (fun V z => (ev_def β.1 p s h V z).symm.trans ((hβ p s h V z).trans (congrArg _ (ev_def α.1 p s h V z))))
        htQ huniq U y)
  exact key
end GlobalTheory.EtC.Tr
