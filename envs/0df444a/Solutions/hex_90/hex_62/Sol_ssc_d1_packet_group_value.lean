-- Prove2me | solution 1 for ssc_d1_packet_group_value
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:34.876029+00:00
-- url     : https://prove2.me/submissions/a7140611-4596-4729-a982-09593b197560

import Definitions.hex_88.hex_f0.Def_SscPacketEntry
import Theorems.hex_c8.hex_f7.Thm_ssc_d1_packet_factorization
import Theorems.hex_a4.hex_ba.Thm_ssc_d1_packet_coefficient


theorem solution {R : Type} [CommSemiring R] {n old packets : ℕ}
    (left : Fin old → List (Fin n)) (right : Fin packets → List (Fin n))
    (entry : Fin old → List Bool → R) {σ τ : Fin packets → Type}
    [∀ v, Fintype (σ v)] [∀ v, DecidableEq (σ v)] [∀ v, Fintype (τ v)]
    (rows : ∀ v, List Bool → List (R × (σ v → R)))
    (forms : ∀ v, List Bool → τ v → R)
    (target : (Σ v, σ v) →₀ ℕ) (source : ∀ v, τ v → ℕ) :
    let retained := fun (x : Fin n → Bool) => Finset.univ.prod (fun v => entry v ((left v).map x))
    let polynomial := fun (x : Fin n → Bool) => MvPolynomial.C (retained x) *
      Finset.univ.prod (fun v => MvPolynomial.rename (Sigma.mk v)
        (((rows v ((right v).map x)).map Ssc.D1.affineRow).prod))
    Finset.univ.sum (fun x : Fin n → Bool => (polynomial x).coeff target *
      Finset.univ.prod (fun v => Finset.univ.prod (fun z => forms v ((right v).map x) z ^ source v z))) =
    Finset.univ.sum (fun x : Fin n → Bool => retained x * Finset.univ.prod (fun v =>
      Ssc.D1.packetTensor (rows v) (forms v) (target.split v) (source v) ((right v).map x))) := by
  classical
  dsimp only
  apply Finset.sum_congr rfl
  intro x _
  rw [MvPolynomial.coeff_C_mul,ssc_d1_packet_factorization,mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  unfold Ssc.D1.packetTensor
  rw [ssc_d1_packet_coefficient]
