-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.quadratic_to_bilinear
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:40:47.186532+00:00
-- url     : https://prove2.me/submissions/fea1cbe2-4a6a-430f-820e-f5ea09413853

import Theorems.hex_62.hex_0e.Thm_NetworkEquilibriumCLS_LinearNash_boolean_local_search
import Theorems.hex_c5.hex_50.Thm_NetworkEquilibriumCLS_LinearNash_phi_decode_correct
import Theorems.hex_e1.hex_23.Thm_NetworkEquilibriumCLS_LinearNash_phi_encode_poly
import Theorems.hex_01.hex_fd.Thm_NetworkEquilibriumCLS_LinearNash_phi_decode_poly
import Theorems.hex_21.hex_33.Thm_NetworkEquilibriumCLS_LinearNash_encQuadratic_injective

open NetworkEquilibriumCLS.LinearNash

theorem solution : SearchReduces quadraticSearch bilinearSearch := by
  obtain ⟨fB, gB, hfB, hgB, hB⟩ := boolean_local_search
  obtain ⟨F, hF, hFs⟩ := phi_encode_poly fB hfB
  obtain ⟨D, hD, hDs⟩ := phi_decode_poly gB hgB
  refine ⟨F, D, hF, hD, ?_⟩
  rintro s ⟨m, hm, p, rfl⟩
  obtain ⟨⟨n, hn, h, hh⟩, hBa⟩ := hB _ ⟨m, hm, p, rfl⟩
  have hFx : F (encQuadratic p) = encQuadratic (phiQuadratic p h) := hFs m p n h hh.symm
  refine ⟨⟨n * (2 * m + 2), Nat.mul_pos hn (by omega), phiQuadratic p h, ?_, hFx.symm⟩, ?_⟩
  · intro k
    simp [phiQuadratic]
  rintro t ⟨M, hM, p'', hp'', z, rfl, hkkt⟩
  rw [hFx] at hp''
  obtain ⟨rfl, hpe⟩ := encQuadratic_injective _ _ hp''
  cases hpe
  obtain ⟨hinl, hinr⟩ := phi_decode_correct m n hm hn p h z hkkt
  obtain ⟨hDl, hDr⟩ := hDs m p (List.ofFn z)
  rcases hdec : bilinearDecode m (List.ofFn z) with w | b
  · obtain ⟨w', hw', hk⟩ := hinl w hdec
    have : D (pairCode (encQuadratic p) (encVector z)) = encVector w' := by
      rw [show encVector z = encList encRat (List.ofFn z) from rfl, hDl w hdec, ← hw']; rfl
    exact ⟨m, hm, p, rfl, w', this.symm, hk⟩
  · obtain ⟨b', hb', hloc⟩ := hinr b hdec
    have : D (pairCode (encQuadratic p) (encVector z)) = gB (pairCode (encQuadratic p) b) :=
      hDr b hdec
    change quadraticSearch.answer (encQuadratic p) (D (pairCode (encQuadratic p) (encVector z)))
    rw [this]
    exact hBa b ⟨n, hn, h, hh, b', hb'.symm, hloc⟩
