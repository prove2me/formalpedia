-- Prove2me | solution 1 for APSCounting893.Main.interval_initial_jacobian_inverse_entry_access_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T00:38:47.53826+00:00
-- url     : https://prove2.me/submissions/e3bbf4cc-aa42-496d-a2fd-2c3837bba9bd

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Image
import Mathlib.Data.Rat.Cast.Defs
import Theorems.hex_e9.hex_61.Thm_APSCounting893_Main_initial_jacobian_inverse_entry_access_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
def skipNaturalIndex (q t : ℕ) : ℕ:=if t < q then t else t+1
lemma skipNaturalIndex_succAbove {n : ℕ} (q : Fin (n+1)) (t : Fin n) :
    skipNaturalIndex q.val t.val=(q.succAbove t).val := by
  by_cases ht : t.val < q.val <;> simp [skipNaturalIndex,Fin.succAbove,Fin.lt_def,ht]
lemma product_erase_fin_eq {M : Type} [CommMonoid M] {n : ℕ}
    (q : Fin (n+1)) (f : Fin (n+1) → M) :
    (∏ t : Fin n,f (q.succAbove t))=∏ k∈Finset.univ.erase q,f k := by
  classical
  apply Finset.prod_bij (fun t _=>q.succAbove t)
  · intro t ht
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    exact Fin.succAbove_ne q t
  · intro t ht s hs he
    exact Fin.succAbove_right_injective he
  · intro k hk
    have hNe : k≠q:=(Finset.mem_erase.mp hk).1
    obtain ⟨t,ht⟩:=Fin.exists_succAbove_eq hNe
    exact ⟨t,Finset.mem_univ t,ht⟩
  · intro t ht
    rfl
noncomputable def rationalIntegerInterval (s d : ℕ) : Finset ℚ:=
  Finset.univ.image (fun t : Fin (d+1)=>((s+t.val+1 : ℕ) : ℚ))
lemma rationalIntegerInterval_map_injective (s d : ℕ) :
    Function.Injective (fun t : Fin (d+1)=>((s+t.val+1 : ℕ) : ℚ)) := by
  intro t u h
  apply Fin.ext
  have hn : s+t.val+1=s+u.val+1:=Nat.cast_injective h
  omega
lemma integer_interval_erase_product {M : Type} [CommMonoid M]
    (s d : ℕ) (q : Fin (d+1)) (f : ℚ → M) :
    (∏ z∈(rationalIntegerInterval s d).erase ((s+q.val+1 : ℕ) : ℚ),f z)=
      ∏ t : Fin d,f ((s+skipNaturalIndex q.val t.val+1 : ℕ) : ℚ) := by
  classical
  have hf:=rationalIntegerInterval_map_injective s d
  have hErase : (rationalIntegerInterval s d).erase ((s+q.val+1 : ℕ) : ℚ)=
      (Finset.univ.erase q).image (fun t : Fin (d+1)=>((s+t.val+1 : ℕ) : ℚ)) := by
    simpa only [rationalIntegerInterval] using (Finset.image_erase hf Finset.univ q).symm
  rw [hErase,Finset.prod_image hf.injOn,←product_erase_fin_eq q]
  apply Finset.prod_congr rfl
  intro t ht
  rw [skipNaturalIndex_succAbove]
lemma product_fin_rectangle {M : Type} [CommMonoid M]
    (d n : ℕ) (f : ℕ → ℕ → M) :
    (∏ q : Fin (d*n),f (q.val/n) (q.val%n))=
      ∏ i : Fin d,∏ k : Fin n,f i.val k.val := by
  have h:=Equiv.prod_comp (finProdFinEquiv.symm : Fin (d*n) ≃ Fin d × Fin n)
    (fun q : Fin d × Fin n=>f q.1.val q.2.val)
  change (∏ q : Fin (d*n),f (q.val/n) (q.val%n))=
    ∏ q : Fin d × Fin n,f q.1.val q.2.val at h
  exact h.trans (Fintype.prod_prod_type (fun q : Fin d × Fin n=>f q.1.val q.2.val))
def initialDenominatorOperandU (m d s q col : ℕ) (r : ℕ → ℕ) (t : ℕ) : ℕ:=
  if t < m then r col else s+skipNaturalIndex q ((t-m)/(m+1))+1
def initialDenominatorOperandV (m col : ℕ) (r : ℕ → ℕ) (t : ℕ) : ℕ:=
  if t < m then r (skipNaturalIndex col t) else r ((t-m)%(m+1))
lemma initial_integer_interval_denominator_factors
    (m d s : ℕ) (q : Fin (d+1)) (col : Fin (m+1)) (r : ℕ → ℕ)
    (hSelected : r col.val=s+q.val+1) :
    (∏ t : Fin (m+d*(m+1)),
      (((initialDenominatorOperandU m d s q.val col.val r t.val : ℕ) : ℚ)-
        ((initialDenominatorOperandV m col.val r t.val : ℕ) : ℚ)))=
      (∏ k∈Finset.univ.erase col,((r col.val : ℚ)-(r k.val : ℚ)))*
        ∏ z∈(rationalIntegerInterval s d).erase (r col.val : ℚ),
          ∏ k : Fin (m+1),(z-(r k.val : ℚ)) := by
  classical
  rw [Fin.prod_univ_add (fun t : Fin (m+d*(m+1))=>
    (((initialDenominatorOperandU m d s q.val col.val r t.val : ℕ) : ℚ)-
      ((initialDenominatorOperandV m col.val r t.val : ℕ) : ℚ)))]
  have hLeft :
      (∏ t : Fin m,
        (((initialDenominatorOperandU m d s q.val col.val r (Fin.castAdd (d*(m+1)) t).val : ℕ) : ℚ)-
          ((initialDenominatorOperandV m col.val r (Fin.castAdd (d*(m+1)) t).val : ℕ) : ℚ)))=
        ∏ k∈Finset.univ.erase col,((r col.val : ℚ)-(r k.val : ℚ)) := by
    rw [←product_erase_fin_eq col]
    apply Finset.prod_congr rfl
    intro t ht
    simp only [initialDenominatorOperandU,initialDenominatorOperandV,Fin.val_castAdd,
      if_pos t.isLt,skipNaturalIndex_succAbove]
  have hRight :
      (∏ t : Fin (d*(m+1)),
        (((initialDenominatorOperandU m d s q.val col.val r (Fin.natAdd m t).val : ℕ) : ℚ)-
          ((initialDenominatorOperandV m col.val r (Fin.natAdd m t).val : ℕ) : ℚ)))=
        ∏ z∈(rationalIntegerInterval s d).erase (r col.val : ℚ),
          ∏ k : Fin (m+1),(z-(r k.val : ℚ)) := by
    have hNot (t : ℕ) : ¬ m+t < m:=by omega
    simp only [initialDenominatorOperandU,initialDenominatorOperandV,Fin.val_natAdd,
      hNot,ite_false,Nat.add_sub_cancel_left]
    rw [product_fin_rectangle d (m+1) (fun b k=>
      (((s+skipNaturalIndex q.val b+1 : ℕ) : ℚ)-(r k : ℚ)))]
    rw [hSelected,integer_interval_erase_product]
  rw [hLeft,hRight]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def intervalDenominatorCount (m d : Word → ℕ) (x : Word) : ℕ:=m x+d x*(m x+1)
def intervalDenominatorU (m d s q col : Word → ℕ) (r : Word × ℕ → ℕ)
    (p : Word × ℕ) : ℕ:=
  initialDenominatorOperandU (m p.1) (d p.1) (s p.1) (q p.1) (col p.1)
    (fun k=>r (p.1,k)) p.2
def intervalDenominatorV (m col : Word → ℕ) (r : Word × ℕ → ℕ)
    (p : Word × ℕ) : ℕ:=
  initialDenominatorOperandV (m p.1) (col p.1) (fun k=>r (p.1,k)) p.2
lemma native_intervalDenominatorCount (m d : Word → ℕ)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat) :
    ComputableTidilyInPolyTime (intervalDenominatorCount m d) encBits encNat :=
  binary_add' hm (binary_mul' hd (binary_add' hm (const 1)))
lemma native_intervalDenominatorU (m d s q col : Word → ℕ) (r : Word × ℕ → ℕ)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hq : ComputableTidilyInPolyTime q encBits encNat)
    (hcol : ComputableTidilyInPolyTime col encBits encNat)
    (hr : ComputableTidilyInPolyTime r (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (intervalDenominatorU m d s q col r) (encPair encBits encNat) encNat := by
  have hx:=fst encBits encNat
  have ht:=snd encBits encNat
  have hM:=hm.comp hx
  have hQ:=hq.comp hx
  have hK:=binary_div' (binary_sub' ht hM) (binary_add' hM (const 1))
  have hSkip:=ite_decide (binary_lt' hK hQ) hK (binary_add' hK (const 1))
  have hLeft:=hr.comp (hx.prod (hcol.comp hx))
  have hRight:=binary_add' (binary_add' (hs.comp hx) hSkip) (const 1)
  exact ite_decide (binary_lt' ht hM) hLeft hRight
lemma native_intervalDenominatorV (m col : Word → ℕ) (r : Word × ℕ → ℕ)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hcol : ComputableTidilyInPolyTime col encBits encNat)
    (hr : ComputableTidilyInPolyTime r (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (intervalDenominatorV m col r) (encPair encBits encNat) encNat := by
  have hx:=fst encBits encNat
  have ht:=snd encBits encNat
  have hM:=hm.comp hx
  have hCol:=hcol.comp hx
  have hSkip:=ite_decide (binary_lt' ht hCol) ht (binary_add' ht (const 1))
  have hL:=binary_mod' (binary_sub' ht hM) (binary_add' hM (const 1))
  exact ite_decide (binary_lt' ht hM) (hr.comp (hx.prod hSkip)) (hr.comp (hx.prod hL))
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma interval_initial_jacobian_inverse_entry_access_with_retained_oracle_proof
    (F m d s q col : Word → ℕ) (roots : Word × ℕ → ℕ) (source : Word → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hq : ComputableTidilyInPolyTime q encBits encNat)
    (hcol : ComputableTidilyInPolyTime col encBits encNat)
    (hRoots : ComputableTidilyInPolyTime roots (encPair encBits encNat) encNat)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+26638) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 8 true++x)=F x) ∧
      ∀ (x : Word) (A : Fin (m x+1) → Finset ℚ)
        (hA : ∀ i k,i≠k → Disjoint (A i) (A k))
        (hr : ∀ k : Fin (m x+1),(roots (x,k.val) : ℚ)∈A k)
        (i k : Fin (m x+1)),
        col x=k.val → q x < d x+1 → roots (x,k.val)=s x+q x+1 →
        A k=rationalIntegerInterval (s x) (d x) →
        rationalNodeValue F (source x)=
          (∏ l∈Finset.univ.erase k,(Polynomial.X-Polynomial.C (roots (x,l.val) : ℚ))).coeff i.val →
        let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun a b=>
          MvPolynomial.eval (initialRootCoordinates (fun l : Fin (m x+1)=>(roots (x,l.val) : ℚ)))
            (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))
        rationalNodeValue G (formulaNodeCode x [])=J⁻¹ i k := by
  let N:=intervalDenominatorCount m d
  let U:=intervalDenominatorU m d s q col roots
  let V:=intervalDenominatorV m col roots
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hCarry,hValue⟩:=
    initial_jacobian_inverse_entry_access_with_retained_oracle F N U V source j c h
      hBits hHeight hPositive (native_intervalDenominatorCount m d hm hd)
      (native_intervalDenominatorU m d s q col roots hm hs hq hcol hRoots)
      (native_intervalDenominatorV m col roots hm hcol hRoots) hSource
  refine ⟨G,C,D,hG,hGHeight,hGPos,hCarry,?_⟩
  intro x A hA hr i k hCol hQ hSelected hInterval hNumerator
  apply hValue x A hA (fun l : Fin (m x+1)=>(roots (x,l.val) : ℚ)) hr i k hNumerator
  have hFactors:=initial_integer_interval_denominator_factors (m x) (d x) (s x)
    ⟨q x,hQ⟩ k (fun l=>roots (x,l)) hSelected
  dsimp only [N,U,V,intervalDenominatorCount,intervalDenominatorU,intervalDenominatorV]
  rw [hCol,hInterval]
  exact hFactors
end APSCounting893.Main
end Component_3

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F m d s q col : Word → ℕ) (roots : Word × ℕ → ℕ) (source : Word → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hq : ComputableTidilyInPolyTime q encBits encNat)
    (hcol : ComputableTidilyInPolyTime col encBits encNat)
    (hRoots : ComputableTidilyInPolyTime roots (encPair encBits encNat) encNat)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+26638) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 8 true++x)=F x) ∧
      ∀ (x : Word) (A : Fin (m x+1) → Finset ℚ)
        (hA : ∀ i k,i≠k → Disjoint (A i) (A k))
        (hr : ∀ k : Fin (m x+1),(roots (x,k.val) : ℚ)∈A k)
        (i k : Fin (m x+1)),
        col x=k.val → q x < d x+1 → roots (x,k.val)=s x+q x+1 →
        A k=Finset.univ.image (fun t : Fin (d x+1)=>((s x+t.val+1 : ℕ) : ℚ)) →
        rationalNodeValue F (source x)=
          (∏ l∈Finset.univ.erase k,(Polynomial.X-Polynomial.C (roots (x,l.val) : ℚ))).coeff i.val →
        let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun a b=>
          MvPolynomial.eval (initialRootCoordinates (fun l : Fin (m x+1)=>(roots (x,l.val) : ℚ)))
            (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=J⁻¹ i k := by
  exact interval_initial_jacobian_inverse_entry_access_with_retained_oracle_proof F m d s q col roots source j c h hBits hHeight hPositive hm hd hs hq hcol hRoots hSource
