-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.complement_projector_laws
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:26:23.202104+00:00
-- url     : https://prove2.me/submissions/af41ef85-9fdb-4c12-a078-8037a5845706

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_fd.hex_1f.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_comm
import Theorems.hex_41.hex_f9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_congr
import Theorems.hex_66.hex_60.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_mul
import Theorems.hex_a7.hex_05.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_neg
import Theorems.hex_52.hex_d4.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_zero
import Theorems.hex_60.hex_77.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_refl
import Theorems.hex_d0.hex_d7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_symm
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans
import Theorems.hex_c6.hex_d9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_add
import Theorems.hex_c6.hex_73.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_assoc
import Theorems.hex_da.hex_71.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_comm
import Theorems.hex_2e.hex_8b.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_congr
import Theorems.hex_a2.hex_53.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_neg_congr
import Theorems.hex_cf.hex_9b.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_sub_congr
import Theorems.hex_ad.hex_96.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_add
import Theorems.hex_c0.hex_af.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_congr
import Theorems.hex_7f.hex_e1.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_const_one
import Theorems.hex_d3.hex_31.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_mul_right
import Theorems.hex_43.hex_0a.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_swap
import Theorems.hex_24.hex_cd.Thm_Airr_9SNABH_GaussianSteeringMultimode_matMul_assoc
import Theorems.hex_74.hex_82.Thm_Airr_9SNABH_GaussianSteeringMultimode_matMul_congr_left
import Theorems.hex_ef.hex_4f.Thm_Airr_9SNABH_GaussianSteeringMultimode_matMul_congr_right
import Theorems.hex_6c.hex_93.Thm_Airr_9SNABH_GaussianSteeringMultimode_matMul_id_left
import Theorems.hex_1f.hex_d4.Thm_Airr_9SNABH_GaussianSteeringMultimode_matMul_id_right
import Theorems.hex_6f.hex_01.Thm_Airr_9SNABH_GaussianSteeringMultimode_matTrace_mul_comm

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution {M m : Nat} (B : MatQ M m) (Ginv : MatQ m m)
    (hSym : matTrans Ginv ≈ₘ Ginv)
    (hInv : matMul (matMul (matTrans B) B) Ginv ≈ₘ matId m) :
    let Q := matMul (matMul B Ginv) (matTrans B)
    let P := matSub (matId M) Q
    (matTrans Q ≈ₘ Q) ∧
    (matMul Q Q ≈ₘ Q) ∧
    (matTrace Q ≈ RatQ.ofInt (m : Int)) ∧
    (matTrans P ≈ₘ P) ∧
    (matMul P P ≈ₘ P) ∧
    (matTrace P ≈ RatQ.ofInt ((M : Int) - (m : Int))) := by
  intro Q P
  have hQsym : matTrans Q ≈ₘ Q := by
    intro i j
    unfold matTrans Q matMul
    -- ((B Ginv) B^T)_{ji} = sum_s (sum_r B_{jr} Ginv_{rs}) B_{is}
    --                     = sum_r (sum_s B_{is} Ginv_{sr}) B_{jr} = Q_{ij}
    have h1 : finSum m (fun s => finSum m (fun r => B j r * Ginv r s) * B i s)
            ≈ finSum m (fun s => finSum m (fun r => (B j r * Ginv r s) * B i s)) :=
      finSum_congr (fun s => RatQ.equiv_symm (finSum_mul_right m _ (B i s)))
    have h2 := finSum_swap m m (fun s r => (B j r * Ginv r s) * B i s)
    have h3 : finSum m (fun r => finSum m (fun s => (B j r * Ginv r s) * B i s))
            ≈ finSum m (fun r => finSum m (fun s => (B i s * Ginv s r) * B j r)) :=
      finSum_congr (fun r => finSum_congr (fun s => by
        have hs : Ginv r s ≈ Ginv s r := hSym s r
        have p1 := RatQ.mul_congr (RatQ.mul_congr (RatQ.equiv_refl (B j r)) hs) (RatQ.equiv_refl (B i s))
        refine RatQ.equiv_trans p1 ?_
        refine RatQ.equiv_trans (RatQ.mul_comm (B j r * Ginv s r) (B i s)) ?_
        refine RatQ.equiv_trans (RatQ.equiv_symm (RatQ.mul_assoc (B i s) (B j r) (Ginv s r))) ?_
        refine RatQ.equiv_trans (RatQ.mul_congr (RatQ.mul_comm (B i s) (B j r)) (RatQ.equiv_refl (Ginv s r))) ?_
        refine RatQ.equiv_trans (RatQ.mul_assoc (B j r) (B i s) (Ginv s r)) ?_
        exact RatQ.mul_comm (B j r) (B i s * Ginv s r)))
    have h4 : finSum m (fun r => finSum m (fun s => (B i s * Ginv s r) * B j r))
            ≈ finSum m (fun r => finSum m (fun s => B i s * Ginv s r) * B j r) :=
      finSum_congr (fun r => finSum_mul_right m (fun s => B i s * Ginv s r) (B j r))
    exact RatQ.equiv_trans h1 (RatQ.equiv_trans h2 (RatQ.equiv_trans h3 h4))
  have hQidem : matMul Q Q ≈ₘ Q := by
    intro i j
    -- Q Q = ((B Ginv) B^T) ((B Ginv) B^T)
    --     = (B Ginv) (B^T ((B Ginv) B^T))
    --     = (B Ginv) (((B^T B) Ginv) B^T)
    --     = (B Ginv) (I_m B^T) = (B Ginv) B^T = Q
    have s1 := matMul_assoc (matMul B Ginv) (matTrans B) Q i j
    have s2 : matMul (matTrans B) Q ≈ₘ matMul (matMul (matMul (matTrans B) B) Ginv) (matTrans B) := by
      intro a b
      have p1 := RatQ.equiv_symm (matMul_assoc (matTrans B) (matMul B Ginv) (matTrans B) a b)
      have p2 := matMul_congr_left (fun u v => RatQ.equiv_symm (matMul_assoc (matTrans B) B Ginv u v)) (matTrans B) a b
      exact RatQ.equiv_trans p1 p2
    have s3 := matMul_congr_right (matMul B Ginv) s2 i j
    have s4 := matMul_congr_right (matMul B Ginv) (matMul_congr_left hInv (matTrans B)) i j
    have s5 := matMul_congr_right (matMul B Ginv) (matMul_id_left (matTrans B)) i j
    exact RatQ.equiv_trans s1 (RatQ.equiv_trans s3 (RatQ.equiv_trans s4 s5))
  have hQtr : matTrace Q ≈ RatQ.ofInt (m : Int) := by
    -- Tr((B Ginv) B^T) = Tr(B^T (B Ginv)) = Tr((B^T B) Ginv) = Tr(I_m) = m
    have t1 := matTrace_mul_comm (matMul B Ginv) (matTrans B)
    have t2 : matTrace (matMul (matTrans B) (matMul B Ginv)) ≈ matTrace (matMul (matMul (matTrans B) B) Ginv) :=
      finSum_congr (fun r => RatQ.equiv_symm (matMul_assoc (matTrans B) B Ginv r r))
    have t3 : matTrace (matMul (matMul (matTrans B) B) Ginv) ≈ matTrace (matId m) :=
      finSum_congr (fun r => hInv r r)
    have t4 : matTrace (matId m) ≈ RatQ.ofInt (m : Int) := by
      unfold matTrace matId
      refine RatQ.equiv_trans (finSum_congr (fun r => by simp [RatQ.equiv_refl])) (finSum_const_one m)
    exact RatQ.equiv_trans t1 (RatQ.equiv_trans t2 (RatQ.equiv_trans t3 t4))
  have hPsym : matTrans P ≈ₘ P := by
    intro i j
    unfold matTrans P matSub matId
    have hid : (if j = i then (1 : RatQ) else 0) ≈ (if i = j then 1 else 0) := by
      by_cases h : i = j
      · subst h; simp [RatQ.equiv_refl]
      · have h' : j ≠ i := Ne.symm h; simp [h, h', RatQ.equiv_refl]
    exact RatQ.sub_congr hid (hQsym i j)
  have hPtr : matTrace P ≈ RatQ.ofInt ((M : Int) - (m : Int)) := by
    unfold matTrace P matSub
    have h1 := finSum_add M (fun i => matId M i i) (fun i => -Q i i)
    have h2 : finSum M (fun i => matId M i i) ≈ RatQ.ofInt (M : Int) := by
      unfold matId
      exact RatQ.equiv_trans (finSum_congr (fun _ => by simp [RatQ.equiv_refl])) (finSum_const_one M)
    have h3 : finSum M (fun i => -Q i i) ≈ -matTrace Q := by
      have aux : ∀ (n : Nat) (f : Fin n → RatQ), finSum n (fun i => -f i) ≈ -finSum n f := by
        intro n f
        induction n with
        | zero => change (-0) * (1 : Int) = (-0) * 1; rfl
        | succ n ih =>
            simp only [finSum]
            refine RatQ.equiv_trans (RatQ.add_congr (ih (fun i => f i.castSucc)) (RatQ.equiv_refl _)) ?_
            let x := finSum n (fun i => f i.castSucc); let y := f ⟨n, Nat.lt_succ_self n⟩
            change ((-x.num) * y.den + (-y.num) * x.den) * ((x.den * y.den : Nat) : Int) =
                   (-(x.num * y.den + y.num * x.den)) * ((x.den * y.den : Nat) : Int)
            rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
      exact aux M (fun i => Q i i)
    refine RatQ.equiv_trans h1 ?_
    refine RatQ.equiv_trans (RatQ.add_congr h2 (RatQ.equiv_trans h3 (RatQ.neg_congr hQtr))) ?_
    change ((M : Int) * (1 : Nat) + (-(m : Int)) * (1 : Nat)) * (1 : Int)
         = ((M : Int) - (m : Int)) * ((1 * 1 : Nat) : Int)
    omega
  have hPidem : matMul P P ≈ₘ P := by
    intro i j
    unfold matMul P matSub
    -- sum_r (I_{ir} - Q_{ir})(I_{rj} - Q_{rj}) = (I^2)_{ij} - (IQ)_{ij} - (QI)_{ij} + (Q^2)_{ij} = I_{ij} - Q_{ij}
    have hsplit : ∀ r : Fin M,
        (matId M i r - Q i r) * (matId M r j - Q r j)
        ≈ (matId M i r * matId M r j + (-(matId M i r * Q r j)))
          + ((-(Q i r * matId M r j)) + Q i r * Q r j) := by
      intro r
      let a := matId M i r; let b := Q i r; let c := matId M r j; let d := Q r j
      have hnegR : ∀ u v : RatQ, u * (-v) ≈ -(u * v) := by
        intro u v; change (u.num * (-v.num)) * ((u.den * v.den : Nat) : Int) = (-(u.num * v.num)) * ((u.den * v.den : Nat) : Int); rw [Int.mul_neg]
      have hnegL : ∀ u v : RatQ, (-u) * v ≈ -(u * v) := by
        intro u v; change ((-u.num) * v.num) * ((u.den * v.den : Nat) : Int) = (-(u.num * v.num)) * ((u.den * v.den : Nat) : Int); rw [Int.neg_mul]
      have hneg2 : (-b) * (-d) ≈ b * d := by
        change ((-b.num) * (-d.num)) * ((b.den * d.den : Nat) : Int) = (b.num * d.num) * ((b.den * d.den : Nat) : Int); rw [Int.neg_mul_neg]
      have h1 := RatQ.add_mul a (-b) (c - d)
      have h2 := RatQ.add_congr (RatQ.mul_add a c (-d)) (RatQ.mul_add (-b) c (-d))
      have h3 := RatQ.add_congr (RatQ.add_congr (RatQ.equiv_refl (a * c)) (hnegR a d)) (RatQ.add_congr (hnegL b c) hneg2)
      exact RatQ.equiv_trans h1 (RatQ.equiv_trans h2 h3)
    have hsum := RatQ.equiv_trans (finSum_congr hsplit) (finSum_add M _ _)
    have h12 := finSum_add M (fun r => matId M i r * matId M r j) (fun r => -(matId M i r * Q r j))
    have h34 := finSum_add M (fun r => -(Q i r * matId M r j)) (fun r => Q i r * Q r j)
    refine RatQ.equiv_trans hsum (RatQ.equiv_trans (RatQ.add_congr h12 h34) ?_)
    have hnegSum : ∀ (f : Fin M → RatQ), finSum M (fun r => -f r) ≈ -finSum M f := by
      intro f
      have aux : ∀ (n : Nat) (g : Fin n → RatQ), finSum n (fun r => -g r) ≈ -finSum n g := by
        intro n g
        induction n with
        | zero => change (-0) * (1 : Int) = (-0) * 1; rfl
        | succ n ih =>
            simp only [finSum]
            refine RatQ.equiv_trans (RatQ.add_congr (ih (fun r => g r.castSucc)) (RatQ.equiv_refl _)) ?_
            let x := finSum n (fun r => g r.castSucc); let y := g ⟨n, Nat.lt_succ_self n⟩
            change ((-x.num) * y.den + (-y.num) * x.den) * ((x.den * y.den : Nat) : Int) =
                   (-(x.num * y.den + y.num * x.den)) * ((x.den * y.den : Nat) : Int)
            rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
      exact aux M f
    have t1 : finSum M (fun r => matId M i r * matId M r j) ≈ matId M i j := matMul_id_left (matId M) i j
    have t2 : finSum M (fun r => -(matId M i r * Q r j)) ≈ -Q i j :=
      RatQ.equiv_trans (hnegSum (fun r => matId M i r * Q r j)) (RatQ.neg_congr (matMul_id_left Q i j))
    have t3 : finSum M (fun r => -(Q i r * matId M r j)) ≈ -Q i j :=
      RatQ.equiv_trans (hnegSum (fun r => Q i r * matId M r j)) (RatQ.neg_congr (matMul_id_right Q i j))
    have t4 : finSum M (fun r => Q i r * Q r j) ≈ Q i j := hQidem i j
    refine RatQ.equiv_trans (RatQ.add_congr (RatQ.add_congr t1 t2) (RatQ.add_congr t3 t4)) ?_
    have hc : (-Q i j) + Q i j ≈ 0 := RatQ.equiv_trans (RatQ.add_comm (-Q i j) (Q i j)) (RatQ.add_neg (Q i j))
    exact RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl (matId M i j - Q i j)) hc) (RatQ.add_zero _)
  exact ⟨hQsym, hQidem, hQtr, hPsym, hPidem, hPtr⟩
