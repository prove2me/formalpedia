-- Prove2me | solution 1 for APSCounting893.Main.quotient_residue_from_modular_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:58:46.180163+00:00
-- url     : https://prove2.me/submissions/ac72c0e7-0158-4b58-97bc-88ee0ec27f35

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Mathlib
import Mathlib.Algebra.DualNumber
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def modAdd (p a b : ℕ) : ℕ := (a+b)%p
def modMul (p a b : ℕ) : ℕ := (a*b)%p
def modSub (p a b : ℕ) : ℕ := (a%p+p-b%p)%p
def modSigned (p : ℕ) (a : Bool × ℕ) : ℕ :=
  if a.1 then modSub p 0 a.2 else a.2%p

lemma native_modAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_add' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_mul' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  have hp := hi.fst'
  exact binary_mod' (binary_sub' (binary_add' (binary_mod' hi.snd'.fst' hp) hp)
    (binary_mod' hi.snd'.snd' hp)) hp

lemma native_modSigned : ComputableTidilyInPolyTime
    (fun q : ℕ × (Bool × ℕ) => modSigned q.1 q.2)
    (encPair encNat (encPair encBool encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encBool encNat))
  have hnegative := native_modSub.comp (hi.fst'.prod ((const 0).prod hi.snd'.snd'))
  have hpositive := binary_mod' hi.snd'.snd' hi.fst'
  exact hi.snd'.fst'.cond hnegative hpositive

abbrev ResidueJet := ℕ × ℕ
abbrev ResidueFraction := ResidueJet × ResidueJet
def encResidueJet : ResidueJet ↪ Word := encPair encNat encNat
def encResidueFraction : ResidueFraction ↪ Word := encPair encResidueJet encResidueJet

def residueJetAdd (p : ℕ) (a b : ResidueJet) : ResidueJet :=
  (modAdd p a.1 b.1,modAdd p a.2 b.2)
def residueJetSub (p : ℕ) (a b : ResidueJet) : ResidueJet :=
  (modSub p a.1 b.1,modSub p a.2 b.2)
def residueJetMul (p : ℕ) (a b : ResidueJet) : ResidueJet :=
  (modMul p a.1 b.1,modAdd p (modMul p a.1 b.2) (modMul p a.2 b.1))

lemma native_residueJetAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  have hprod := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))
  have hleft := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.snd'))
  have hright := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.fst'))
  exact hprod.prod (native_modAdd.comp (hi.fst'.prod (hleft.prod hright)))

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma modAdd_cast (p a b : ℕ) : (modAdd p a b : ZMod p)=(a : ZMod p)+b := by
  simp [modAdd,ZMod.natCast_mod]

lemma modMul_cast (p a b : ℕ) : (modMul p a b : ZMod p)=(a : ZMod p)*b := by
  simp [modMul,ZMod.natCast_mod]

lemma modSub_cast (p a b : ℕ) (hp : 0 < p) :
    (modSub p a b : ZMod p)=(a : ZMod p)-b := by
  have hb : b%p ≤ a%p+p := by have := Nat.mod_lt b hp;omega
  simp [modSub,ZMod.natCast_mod,Nat.cast_sub hb]

lemma modSigned_cast (p : ℕ) (hp : 0 < p) (a : Bool × ℕ) :
    (modSigned p a : ZMod p) = if a.1 then -(a.2 : ZMod p) else (a.2 : ZMod p) := by
  cases a with
  | mk sign value => cases sign <;> simp [modSigned,modSub_cast, hp,ZMod.natCast_mod]

def residueJetCast (p : ℕ) (a : ResidueJet) : DualNumber (ZMod p) :=
  ((a.1 : ZMod p),(a.2 : ZMod p))

def residueFractionCast (p : ℕ) (a : ResidueFraction) :
    DualNumber (ZMod p) × DualNumber (ZMod p) :=
  (residueJetCast p a.1,residueJetCast p a.2)

lemma residueJetAdd_cast (p : ℕ) (a b : ResidueJet) :
    residueJetCast p (residueJetAdd p a b)=residueJetCast p a+residueJetCast p b := by
  apply TrivSqZeroExt.ext
  · change (modAdd p a.1 b.1 : ZMod p) = (a.1 : ZMod p) + b.1
    exact modAdd_cast p a.1 b.1
  · change (modAdd p a.2 b.2 : ZMod p) = (a.2 : ZMod p) + b.2
    exact modAdd_cast p a.2 b.2

lemma residueJetSub_cast (p : ℕ) (hp : 0 < p) (a b : ResidueJet) :
    residueJetCast p (residueJetSub p a b)=residueJetCast p a-residueJetCast p b := by
  apply TrivSqZeroExt.ext
  · change (modSub p a.1 b.1 : ZMod p) = (a.1 : ZMod p) - b.1
    exact modSub_cast p a.1 b.1 hp
  · change (modSub p a.2 b.2 : ZMod p) = (a.2 : ZMod p) - b.2
    exact modSub_cast p a.2 b.2 hp

lemma residueJetMul_cast (p : ℕ) (a b : ResidueJet) :
    residueJetCast p (residueJetMul p a b)=residueJetCast p a*residueJetCast p b := by
  apply TrivSqZeroExt.ext
  · change (modMul p a.1 b.1 : ZMod p) = (a.1 : ZMod p) * b.1
    exact modMul_cast p a.1 b.1
  · change (modAdd p (modMul p a.1 b.2) (modMul p a.2 b.1) : ZMod p) =
      (a.1 : ZMod p)*b.2+(a.2 : ZMod p)*b.1
    simp [modAdd_cast,modMul_cast]

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main

lemma modEq_finset_product {ι : Type} [DecidableEq ι] (p : ι → ℕ) (T : Finset ι)
    (hco : ∀ i ∈ T,∀ j ∈ T,i≠j → Nat.Coprime (p i) (p j)) (a b : ℕ) :
    Nat.ModEq (∏ i ∈ T,p i) a b ↔ ∀ i ∈ T,Nat.ModEq (p i) a b := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert i T hi ih =>
    have hc : Nat.Coprime (p i) (∏ j ∈ T,p j) := Nat.Coprime.prod_right (fun j hj =>
      hco i (by simp) j (by simp [hj]) (fun he => hi (by simpa only [he] using hj)))
    have ht : ∀ k ∈ T,∀ j ∈ T,k≠j → Nat.Coprime (p k) (p j) :=
      fun k hk j hj hkj => hco k (by simp [hk]) j (by simp [hj]) hkj
    rw [Finset.prod_insert hi,←Nat.modEq_and_modEq_iff_modEq_mul hc,ih ht]
    simp

lemma chinese_remainder_reconstruction {ι : Type} [Fintype ι] [DecidableEq ι]
    (p h : ι → ℕ) (hco : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (X : ℕ) (hX : X < ∏ i,p i)
    (hinv : ∀ i,((∏ j ∈ Finset.univ.erase i,p j)*h i)%(p i)=1%(p i)) :
    (∑ i,(X%p i)*h i*(∏ j ∈ Finset.univ.erase i,p j))%(∏ i,p i)=X := by
  let S := ∑ i,(X%p i)*h i*(∏ j ∈ Finset.univ.erase i,p j)
  have hs (i : ι) : Nat.ModEq (p i) S X := by
    have hz : (S : ZMod (p i))=(X : ZMod (p i)) := by
      dsimp only [S]
      rw [Nat.cast_sum,Finset.sum_eq_single i]
      · have hi : ((∏ j ∈ Finset.univ.erase i,p j : ℕ) : ZMod (p i))*(h i : ZMod (p i))=1 := by
          have hh := (ZMod.natCast_eq_natCast_iff' _ _ (p i)).mpr (hinv i)
          simpa only [Nat.cast_mul,Nat.cast_one] using hh
        simp only [Nat.cast_mul,ZMod.natCast_mod]
        calc
          _ = (X : ZMod (p i))*(((∏ j ∈ Finset.univ.erase i,p j : ℕ) : ZMod (p i))*(h i : ZMod (p i))) := by ring
          _ = _ := by rw [hi,mul_one]
      · intro j hj hji
        have hd : p i ∣ ∏ k ∈ Finset.univ.erase j,p k := Finset.dvd_prod_of_mem _
          (by simp only [Finset.mem_erase,Finset.mem_univ,and_true];exact hji.symm)
        have hz : ((∏ k ∈ Finset.univ.erase j,p k : ℕ) : ZMod (p i))=0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hd
        simp only [Nat.cast_mul,hz,mul_zero]
      · simp
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
  have hh := (modEq_finset_product p Finset.univ (fun i _ j _ hij => hco hij) S X).mpr (fun i _ => hs i)
  change S%(∏ i,p i)=X%(∏ i,p i) at hh
  exact hh.trans (Nat.mod_eq_of_lt hX)

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace APSCounting893.Main

lemma crt_extension_candidate_below_old_modulus (M p X Y : ℕ) (hc : Nat.Coprime M p)
    (hX : X < M) (hY : Y < M*p) (hYM : Y%M=X) :
    Y<M ↔ Y%p=X%p := by
  constructor
  · intro h
    have he : Y=X := by simpa only [Nat.mod_eq_of_lt h] using hYM
    exact congrArg (fun n => n%p) he
  · intro h
    have hM : Nat.ModEq M Y X := by change Y%M=X%M;simpa only [Nat.mod_eq_of_lt hX] using hYM
    have hp : Nat.ModEq p Y X := h
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hM,hp⟩
    have hp0 : 0 < p := by nlinarith
    have hx' : X < M*p := lt_of_lt_of_le hX (Nat.le_mul_of_pos_right _ hp0)
    change Y%(M*p)=X%(M*p) at hh
    rw [Nat.mod_eq_of_lt hY,Nat.mod_eq_of_lt hx'] at hh
    simpa only [hh] using hX

lemma quotient_by_basis_product_residue (X B p : ℕ) (bInv : ZMod p)
    (hinv : (B : ZMod p)*bInv=1) :
    ((X/B : ℕ) : ZMod p)=bInv*((X : ZMod p)-((X%B : ℕ) : ZMod p)) := by
  have he := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.mod_add_div X B)
  simp only [Nat.cast_add,Nat.cast_mul] at he
  calc
    _ = ((B : ZMod p)*bInv)*((X/B : ℕ) : ZMod p) := by rw [hinv,one_mul]
    _ = bInv*((B : ZMod p)*((X/B : ℕ) : ZMod p)) := by ring
    _ = _ := by rw [←he];ring

lemma quotient_by_basis_product_bound (B P X : ℕ) (hB : 0 < B) (hX : X < B*P) : X/B<P :=
  (Nat.div_lt_iff_lt_mul hB).mpr (by simpa only [Nat.mul_comm] using hX)

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma crt_quotient_residue_formula (X D p h : ℕ) (hp : p.Prime) (hinv : (D*h)%p=1) :
    (h*((X%p+p-(X%D)%p)%p))%p=(X/D)%p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have he : (D : ZMod p)*(h : ZMod p)=1 := by
    have hh : ((D*h : ℕ) : ZMod p)=((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' (D*h) 1 p).mpr (by simpa only [Nat.mod_eq_of_lt hp.one_lt] using hinv)
    simpa only [Nat.cast_mul,Nat.cast_one] using hh
  have hquot := quotient_by_basis_product_residue X D p (h : ZMod p) he
  have hcast : ((X/D : ℕ) : ZMod p)=(modMul p h (modSub p (X%p) ((X%D)%p)) : ZMod p) := by
    rw [modMul_cast,modSub_cast p _ _ hp.pos]
    simpa only [ZMod.natCast_mod] using hquot
  have hh := (ZMod.natCast_eq_natCast_iff' (X/D) (modMul p h (modSub p (X%p) ((X%D)%p))) p).mp hcast
  simpa only [modMul,modSub,Nat.mod_mod] using hh.symm

end APSCounting893.Main
end Component_4

open APSCounting893.Main
theorem solution (X D p h : ℕ) (hp : p.Prime) (hinv : (D*h)%p=1) :
    (h*((X%p+p-(X%D)%p)%p))%p=(X/D)%p := by
  exact crt_quotient_residue_formula X D p h hp hinv
