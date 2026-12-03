-- Prove2me | solution 1 for GlobalTheory.EtC.Pair.cup_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:32:27.840159+00:00
-- url     : https://prove2.me/submissions/1425c4e0-e6d4-4b27-b883-5c9f8b86b181

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_50.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupGradedCommOfIsFlip
import Theorems.hex_2e.hex_02.Thm_GlobalTheory_EtC_CupFlip_face_eq
import Theorems.hex_b0.hex_a9.Thm_GlobalTheory_EtC_CupFlip_phi_res
import Theorems.hex_eb.hex_73.Thm_GlobalTheory_EtC_CupFlip_phi_along
import Theorems.hex_d4.hex_5e.Thm_GlobalTheory_EtC_CupFlip_phi_d
import Theorems.hex_e4.hex_a6.Thm_GlobalTheory_EtC_CupFlip_phi_aw
import Theorems.hex_99.hex_d9.Thm_GlobalTheory_EtC_CupFlip_phi_wa
import Theorems.hex_5d.hex_c1.Thm_P2M_GlobalTheory_EtC_CupFlip_ev_sub__6ed3ecdd71be
import Theorems.hex_55.hex_eb.Thm_GlobalTheory_EtC_CupSpec_ev_exists
import Theorems.hex_07.hex_d1.Thm_GlobalTheory_EtC_CupSpec_ev_ext
import Theorems.hex_94.hex_b6.Thm_GlobalTheory_EtC_CupSpec_ev_zsmul
import Theorems.hex_57.hex_d9.Thm_GlobalTheory_EtC_CupSpec_sg_smul
import Theorems.hex_c5.hex_b1.Thm_GlobalTheory_EtC_CupSpec_sg_sq
import Theorems.hex_aa.hex_ac.Thm_GlobalTheory_EtC_Pair_aw_exists
import Theorems.hex_f4.hex_d4.Thm_GlobalTheory_EtC_Pair_cup_spec
import Theorems.hex_3d.hex_f7.Thm_GlobalTheory_PrAcyc_key
import Theorems.hex_51.hex_9c.Thm_GlobalTheory_T_exists_alexanderWhitneyDiagonal_swap_homotopy
import Theorems.hex_cf.hex_fa.Thm_P2M_GlobalTheory_EtC_CupSpec_ev___succ_a37ea269c83a
import Theorems.hex_5a.hex_73.Thm_P2M_GlobalTheory_EtC_CupSpec_ev___zero_51d95ea537e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory.EtC.CupSpec GlobalTheory.EtC.CupFlip
namespace GlobalTheory.EtC.Pair
theorem _root_.solution : ∀ (R : Type) [CommRing R] {I J K : Cx R} (μ : Pair I J K) (ν : Pair J I K), μ.IsFlip ν →
    ∀ (E : Spc) {n m k : ℤ} (h : n + m = k) (h' : m + n = k) a b,
      μ.cup E h a b = (n * m).negOnePow • ν.cup E h' b a := by
  intro R _ I J K μ ν hf E n m k h h' a b
  obtain ⟨α, rfl⟩ := a.mk_surjective
  obtain ⟨β, rfl⟩ := b.mk_surjective
  obtain ⟨γ, hγ⟩ := μ.aw_exists E h α β
  obtain ⟨γ', hγ'⟩ := ν.aw_exists E h' β α
  rw [μ.cup_spec E h α β γ hγ, ν.cup_spec E h' β α γ' hγ']
  obtain ⟨hh, -, hd0, hds⟩ := GlobalTheory.T.exists_alexanderWhitneyDiagonal_swap_homotopy
  obtain ⟨θ, hθ⟩ := ev_exists (R := R) (E := E) (I := K) (n := k - 1)
    (fun N s _ U x => phi μ α.1 β.1 s x (hh N)) (fun N s _ V U g x => phi_res μ α.1 β.1 s g x (hh N))
  have key : δ (k - 1) k θ = sg k • (γ.1 - sg (n * m) • γ'.1) := by
    refine ev_ext _ _ fun N t ht U x => ?_
    rw [ev_zsmul, ev_sub', ev_zsmul]
    cases N with
    | zero =>
      rw [ev_δ_zero (by omega) θ U (t - 1) t (by omega) ht x, hθ, phi_d μ α β (t - 1) t (by omega), hd0, map_sub,
        phi_aw μ h hγ 0 t ht x, phi_wa μ hf h' hγ' 0 t ht x, h]
    | succ N =>
      have hb : phi μ α.1 β.1 t x (Pr.bd (hh N)) =
          ∑ i : Fin (N + 2), (-1 : ℤ) ^ (i : ℕ) • ev θ N t (by omega) U (x.face i) := by
        rw [Pr.bd, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, hθ, face_eq, phi_along]
      rw [ev_δ_succ (by omega) θ U N (t - 1) t (by omega) ht x, hθ, phi_d μ α β (t - 1) t (by omega), ← hb, h, sg_smul,
        ← smul_add, ← map_add, hds, map_sub, phi_aw μ h hγ (N + 1) t ht x, phi_wa μ hf h' hγ' (N + 1) t ht x]
  have hmk : ∀ (c : ℤ) (z : Cocycle ((chains R).obj E) K k), CohomologyClass.mk (c • z) = c • CohomologyClass.mk z :=
    fun c z => map_zsmul (AddMonoidHom.mk' CohomologyClass.mk CohomologyClass.mk_add) c z
  rw [Units.smul_def, show (((n * m).negOnePow : ℤˣ) : ℤ) = sg (n * m) from rfl, ← hmk, ← sub_eq_zero,
    ← CohomologyClass.mk_sub, CohomologyClass.mk_eq_zero_iff]
  refine ⟨k - 1, by omega, sg k • θ, ?_⟩
  rw [δ_smul, key, smul_smul, sg_sq, one_smul]
  rfl
end GlobalTheory.EtC.Pair
