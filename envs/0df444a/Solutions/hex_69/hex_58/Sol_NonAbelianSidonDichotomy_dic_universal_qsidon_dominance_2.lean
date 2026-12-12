-- Prove2me | solution 2 for NonAbelianSidonDichotomy.dic_universal_qsidon_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:07:39.653764+00:00
-- url     : https://prove2.me/submissions/224930fa-513c-455a-8090-16dbd8bdb38e

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
import Theorems.hex_ce.hex_15.Thm_NonAbelianSidonDichotomy_dic_gen_qsidon_uv_iff
import Theorems.hex_11.hex_de.Thm_NonAbelianSidonDichotomy_qsidon_forbids_involution_quotient

open NonAbelianSidonDichotomy

theorem solution {H : Type} (Hops : AbGroupOps H) (z : H)
    (hz2 : Hops.mul z z = Hops.one) (hz1 : z ≠ Hops.one) (U : H → Prop)
    (hU : IsLSidon Hops.toGroupOps U) :
    IsLSidon (dicGenOps Hops z hz2) (fun p => if p.2 then p.1 = Hops.one else U p.1) := by
  apply (dic_gen_qsidon_uv_iff Hops z hz2 U (fun v => v = Hops.one)).mpr
  refine ⟨hU, ?_, ?_, ?_, ?_⟩
  · intro a b _ _ ha hb _ _ hab _ _; subst ha; subst hb; exact False.elim (hab rfl)
  · intro _ _ v1 v2 _ _ hv1 hv2 _ hv; subst hv1; subst hv2; exact False.elim (hv rfl)
  · intro u1 u2 v1 v2 _ _ hv1 hv2 heq
    subst hv1; subst hv2
    rw [Hops.mul_one, Hops.mul_one] at heq
    exact ⟨heq, rfl⟩
  · intro u1 u2 v1 v2 hu1 hu2 hv1 hv2 heq
    subst hv1; subst hv2
    rw [Hops.mul_one, Hops.mul_one] at heq
    have hne : u1 ≠ u2 := by
      intro h; subst h
      have h1 : Hops.mul u1 Hops.one = Hops.mul u1 z := by rw [Hops.mul_one]; exact heq
      exact hz1 (mul_left_cancel Hops.toGroupOps h1).symm
    have hq : Hops.mul u1 (Hops.inv u2) = z := by
      rw [heq, Hops.mul_comm u2 z, Hops.mul_assoc, Hops.mul_inv, Hops.mul_one]
    have hno := qsidon_forbids_involution_quotient Hops.toGroupOps U hU u1 u2 hu1 hu2 hne
    rw [hq] at hno
    exact hno hz2
