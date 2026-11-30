-- Prove2me | solution 1 for APSCounting893.Main.explicit_interval_initial_jacobian_inverse_access
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T00:42:17.014001+00:00
-- url     : https://prove2.me/submissions/99e10ea5-6f39-44de-a8b3-1a643245dcc0

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Image
import Mathlib.Data.Rat.Cast.Defs
import Theorems.hex_88.hex_0b.Thm_APSCounting893_Main_interval_initial_jacobian_inverse_entry_access_with_retained_oracle
import Theorems.hex_96.hex_23.Thm_APSCounting893_Main_signed_linear_factor_coefficients_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
noncomputable def excludedRootPolynomial (m col : Word → ℕ) (roots : Word × ℕ → ℕ)
    (x : Word) : Polynomial ℚ:=
  ∏ t : Fin (m x),(Polynomial.X-Polynomial.C (roots (x,skipNaturalIndex (col x) t.val) : ℚ))
def excludedRootFactor (col : Word → ℕ) (roots : Word × ℕ → ℕ) (p : Word × ℕ) : ℕ:=
  roots (p.1,skipNaturalIndex (col p.1) p.2)
lemma native_excludedRootFactor (col : Word → ℕ) (roots : Word × ℕ → ℕ)
    (hcol : ComputableTidilyInPolyTime col encBits encNat)
    (hRoots : ComputableTidilyInPolyTime roots (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (excludedRootFactor col roots) (encPair encBits encNat) encNat := by
  have hx:=fst encBits encNat
  have ht:=snd encBits encNat
  have hSkip:=ite_decide (binary_lt' ht (hcol.comp hx)) ht (binary_add' ht (const 1))
  exact hRoots.comp (hx.prod hSkip)
lemma excludedRootPolynomial_erase (m col : Word → ℕ) (roots : Word × ℕ → ℕ)
    (x : Word) (k : Fin (m x+1)) (hCol : col x=k.val) :
    excludedRootPolynomial m col roots x=
      ∏ l∈Finset.univ.erase k,(Polynomial.X-Polynomial.C (roots (x,l.val) : ℚ)) := by
  rw [←product_erase_fin_eq k]
  unfold excludedRootPolynomial
  apply Finset.prod_congr rfl
  intro t ht
  rw [hCol,skipNaturalIndex_succAbove]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma explicit_interval_initial_jacobian_inverse_access_proof
    (F m d s q row col bound : Word → ℕ) (roots : Word × ℕ → ℕ) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hq : ComputableTidilyInPolyTime q encBits encNat)
    (hrow : ComputableTidilyInPolyTime row encBits encNat)
    (hcol : ComputableTidilyInPolyTime col encBits encNat)
    (hBound : ComputableTidilyInPolyTime bound encBits encNat)
    (hRoots : ComputableTidilyInPolyTime roots (encPair encBits encNat) encNat)
    (hRootBound : ∀ x t,t < m x → roots (x,skipNaturalIndex (col x) t) ≤ bound x) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+27707) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 10 true++x)=F x) ∧
      ∀ (x : Word) (A : Fin (m x+1) → Finset ℚ)
        (hA : ∀ i k,i≠k → Disjoint (A i) (A k))
        (hr : ∀ k : Fin (m x+1),(roots (x,k.val) : ℚ)∈A k)
        (i k : Fin (m x+1)),
        row x=i.val → col x=k.val → q x < d x+1 →
        roots (x,k.val)=s x+q x+1 → A k=rationalIntegerInterval (s x) (d x) →
        let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun a b=>
          MvPolynomial.eval (initialRootCoordinates (fun l : Fin (m x+1)=>(roots (x,l.val) : ℚ)))
            (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))
        rationalNodeValue G (formulaNodeCode x [])=J⁻¹ i k := by
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hCoefficients⟩:=
    signed_linear_factor_coefficients_with_retained_oracle F m bound (excludedRootFactor col roots)
      j c h hBits hHeight hm hBound (native_excludedRootFactor col roots hcol hRoots)
      hRootBound
  let source : Word → Word:=fun x=>frame x++(row x).bits
  have hSource : ComputableTidilyInPolyTime source encBits encBits :=
    bitsAppend (bitsFrame encBits) (natBits.comp hrow)
  have hNumerator (x : Word) :
      rationalNodeValue J (source x)=(excludedRootPolynomial m col roots x).coeff (row x) := by
    have hh:=hCoefficients (source x)
    change rationalNodeValue J (source x)=
      (excludedRootPolynomial m col roots (unframe (source x))).coeff (ofBits (dropFrame (source x))) at hh
    simpa only [source,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits] using hh
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    interval_initial_jacobian_inverse_entry_access_with_retained_oracle J m d s q col roots source
      (j+1069) cj dj hJ hJHeight hJPos hm hd hs hq hcol hRoots hSource
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+1069+26638=j+27707:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (true::true::x)).trans (hJCarry x)
  · intro x A hA hr i k hRow hCol hQ hSelected hInterval
    apply hValue x A hA hr i k hCol hQ hSelected hInterval
    rw [hNumerator,hRow,excludedRootPolynomial_erase m col roots x k hCol]
end APSCounting893.Main
end Component_3

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F m d s q row col bound : Word → ℕ) (roots : Word × ℕ → ℕ) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hs : ComputableTidilyInPolyTime s encBits encNat)
    (hq : ComputableTidilyInPolyTime q encBits encNat)
    (hrow : ComputableTidilyInPolyTime row encBits encNat)
    (hcol : ComputableTidilyInPolyTime col encBits encNat)
    (hBound : ComputableTidilyInPolyTime bound encBits encNat)
    (hRoots : ComputableTidilyInPolyTime roots (encPair encBits encNat) encNat)
    (hRootBound : ∀ x t,t < m x → roots (x,(if t < col x then t else t+1)) ≤ bound x) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+27707) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 10 true++x)=F x) ∧
      ∀ (x : Word) (A : Fin (m x+1) → Finset ℚ)
        (hA : ∀ i k,i≠k → Disjoint (A i) (A k))
        (hr : ∀ k : Fin (m x+1),(roots (x,k.val) : ℚ)∈A k)
        (i k : Fin (m x+1)),
        row x=i.val → col x=k.val → q x < d x+1 →
        roots (x,k.val)=s x+q x+1 → A k=Finset.univ.image (fun t : Fin (d x+1)=>((s x+t.val+1 : ℕ) : ℚ)) →
        let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun a b=>
          MvPolynomial.eval (initialRootCoordinates (fun l : Fin (m x+1)=>(roots (x,l.val) : ℚ)))
            (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=J⁻¹ i k := by
  exact explicit_interval_initial_jacobian_inverse_access_proof F m d s q row col bound roots j c h hBits hHeight hm hd hs hq hrow hcol hBound hRoots hRootBound
