-- Prove2me | solution 1 for ssc_d1_fiber_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:21.886822+00:00
-- url     : https://prove2.me/submissions/c1157ad7-65db-415d-b256-9dae5bd93f04

import Theorems.hex_c8.hex_f7.Thm_ssc_d1_packet_factorization
import Mathlib.Logic.Equiv.Sum


theorem solution {R K Z : Type} [CommSemiring R] [Fintype K] [Fintype Z] [DecidableEq K]
    (key : Z → K) (P : ∀ k : K, MvPolynomial {z : Z // key z=k} R) (d : Z →₀ ℕ) :
    (∏ k : K, MvPolynomial.rename Subtype.val (P k)).coeff d =
      ∏ k : K, (P k).coeff (Finsupp.equivFunOnFinite.symm (fun z => d z.val)) := by
  classical
  let E := Equiv.sigmaFiberEquiv key
  let m := d.mapDomain E.symm
  let B := ∏ k : K, MvPolynomial.rename (Sigma.mk k) (P k)
  have rename : MvPolynomial.rename E B = ∏ k : K, MvPolynomial.rename Subtype.val (P k) := by
    dsimp only [B]
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro k _
    rw [MvPolynomial.rename_rename]
    rfl
  have back : m.mapDomain E=d := by rw [show m=d.mapDomain E.symm from rfl,←Finsupp.mapDomain_comp,E.self_comp_symm,Finsupp.mapDomain_id]
  have split (k : K) : m.split k=Finsupp.equivFunOnFinite.symm (fun z : {z : Z // key z=k} => d z.val) := by
    ext z
    rw [Finsupp.split_apply]
    have val := Finsupp.mapDomain_apply E.symm.injective d (E ⟨k,z⟩)
    rw [E.symm_apply_apply] at val
    exact val
  calc
    _ = (MvPolynomial.rename E B).coeff (m.mapDomain E) := by rw [rename,back]
    _ = B.coeff m := MvPolynomial.coeff_rename_mapDomain _ E.injective B m
    _ = ∏ k : K, (P k).coeff (m.split k) := ssc_d1_packet_factorization P m
    _ = _ := by simp_rw [split]
