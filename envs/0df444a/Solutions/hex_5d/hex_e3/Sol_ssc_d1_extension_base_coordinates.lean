-- Prove2me | solution 1 for ssc_d1_extension_base_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:47.383666+00:00
-- url     : https://prove2.me/submissions/c11c0443-a6af-40b1-96f1-aa03a5f615a0

import Definitions.hex_71.hex_ca.Def_SscExtension


theorem solution {R : Type} [CommRing R] [Nontrivial R] (f : Polynomial R) (mon : f.Monic)
    (positive : 0 < f.natDegree) (ell : ℕ) (P : Polynomial R) (j : ℕ) (hj : j < ell) :
    Ssc.D1.baseCoordinate mon ell (Ssc.D1.intoTower f ell P) j = P.coeff j := by
  let H := P.map (AdjoinRoot.of f)
  have before : (H.modByMonic (Polynomial.X^ell)).coeff j = H.coeff j := by
    have c := Polynomial.X_pow_dvd_iff.mp (Polynomial.dvd_modByMonic_sub H (Polynomial.X^ell)) j hj
    rwa [Polynomial.coeff_sub,sub_eq_zero] at c
  unfold Ssc.D1.baseCoordinate Ssc.D1.intoTower
  change ((AdjoinRoot.modByMonicHom mon)
    ((H.modByMonic (Polynomial.X^ell)).coeff j)).coeff 0=_
  rw [before]
  dsimp only [H]
  rw [Polynomial.coeff_map, ← AdjoinRoot.mk_C (f:=f) (P.coeff j),AdjoinRoot.modByMonicHom_mk]
  have less : (Polynomial.C (P.coeff j)).degree < f.degree := by
    rw [Polynomial.degree_eq_natDegree mon.ne_zero]
    exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast positive)
  rw [(Polynomial.modByMonic_eq_self_iff mon).mpr less]
  simp
