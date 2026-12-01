-- Prove2me | solution 1 for APSCounting893.Main.large_prime_field_presentation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:36:10.881985+00:00
-- url     : https://prove2.me/submissions/c6541174-acc8-49a5-baa4-492d2257f991

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Mathlib.Data.Nat.Size
import Mathlib.FieldTheory.PrimitiveElement
import Theorems.hex_4d.hex_dc.Thm_APSCounting893_Main_large_finite_field_extension
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma finite_field_coordinate_list_flat_length (cs : List ℕ) (L:ℕ)
    (hBits:∀a∈cs,a.bits.length≤L) :
    (cs.flatMap encodeNat).length≤cs.length*(2*L+1) := by
  induction cs with
  | nil=>simp
  | cons a cs ih=>
      have hA:=hBits a (by simp)
      have hTail:=ih (fun a ha=>hBits a (by simp [ha]))
      simp only [List.flatMap_cons,List.length_append,encodeNat,List.length_replicate,
        List.length_cons,List.length_nil] at *
      nlinarith
lemma finite_field_presentation_encoding_length (p:ℕ) (hp:p.Prime)
    (f:Polynomial (ZMod p)) (hf:Irreducible f) :
    ((CoefficientPresentation.finite p hp f hf).encode).length≤
      (f.natDegree+2)*(2*p.bits.length+3) := by
  letI : Fact p.Prime:=⟨hp⟩
  let cs : List ℕ := (List.range (f.natDegree+1)).map (fun i=>(f.coeff i).val)
  have hLength:cs.length=f.natDegree+1 := by simp [cs]
  have hBits : ∀a∈cs,a.bits.length≤p.bits.length := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    simpa only [←Nat.size_eq_bits_len] using
      Nat.size_le_size (Nat.le_of_lt (ZMod.val_lt (f.coeff i)))
  have hFlat := finite_field_coordinate_list_flat_length cs p.bits.length hBits
  have hSize : (f.natDegree+1).bits.length≤f.natDegree+1 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  change ([true]++encodeNat p++encodeList encodeNat cs).length≤_
  simp only [List.length_append,List.length_cons,List.length_nil,encodeList,encodeNat,
    List.length_replicate] at *
  rw [hLength] at *
  nlinarith
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma large_prime_field_presentation_proof (p:ℕ) (hp:p.Prime) (B:ℕ) :
    ∃ (f:Polynomial (ZMod p)) (hf:Irreducible f),f.Monic ∧
      f.natDegree=B.bits.length+1 ∧
      B<Nat.card (CoefficientPresentation.finite p hp f hf).Field ∧
      ((CoefficientPresentation.finite p hp f hf).encode).length≤
        (B.bits.length+3)*(2*p.bits.length+3) := by
  letI : Fact p.Prime:=⟨hp⟩
  let k:=ZMod p
  let E:=FiniteField.Extension k p (B.bits.length+1)
  letI : Algebra k E := FiniteField.instAlgebraExtension k p (B.bits.length+1)
  have hFinite:=large_finite_field_extension k p B
  obtain ⟨alpha,hAlpha⟩ := Field.exists_primitive_element k E
  let f:=minpoly k alpha
  have hIntegral:IsIntegral k alpha:=IsIntegral.of_finite k alpha
  have hf:Irreducible f:=minpoly.irreducible hIntegral
  have hMonic:f.Monic:=minpoly.monic hIntegral
  have hDegree:f.natDegree=B.bits.length+1 := by
    rw [show f.natDegree=Module.finrank k E from
      (Field.primitive_element_iff_minpoly_natDegree_eq k alpha).mp hAlpha]
    exact hFinite.2.1
  let P:=CoefficientPresentation.finite p hp f hf
  letI : Fact (Irreducible f):=⟨hf⟩
  letI : Algebra k P.Field := by
    change Algebra k (AdjoinRoot f)
    infer_instance
  letI : Module.Finite k P.Field := by
    change Module.Finite k (AdjoinRoot f)
    exact (AdjoinRoot.powerBasis hf.ne_zero).finite
  have hRank:Module.finrank k P.Field=f.natDegree := by
    change Module.finrank k (AdjoinRoot f)=f.natDegree
    exact (AdjoinRoot.powerBasis hf.ne_zero).finrank
  have hCardP : Nat.card P.Field=Nat.card k^Module.finrank k P.Field :=
    Module.natCard_eq_pow_finrank (K:=k)
  have hCardE : Nat.card E=Nat.card k^Module.finrank k E :=
    Module.natCard_eq_pow_finrank (K:=k)
  have hCard:Nat.card P.Field=Nat.card E := by
    rw [hCardP,hCardE,hRank,hDegree,hFinite.2.1]
  refine ⟨f,hf,hMonic,hDegree,?_,?_⟩
  · change B<Nat.card P.Field
    rw [hCard]
    exact hFinite.1
  · have hEncoding:=finite_field_presentation_encoding_length p hp f hf
    simpa only [hDegree,Nat.add_assoc,show (1:ℕ)+2=3 from rfl] using hEncoding
end APSCounting893.Main
end Component_1

open APSCounting893.Main
theorem solution (p:ℕ) (hp:p.Prime) (B:ℕ) :
    ∃ (f:Polynomial (ZMod p)) (hf:Irreducible f),f.Monic ∧
      f.natDegree=B.bits.length+1 ∧
      B<Nat.card (CoefficientPresentation.finite p hp f hf).Field ∧
      ((CoefficientPresentation.finite p hp f hf).encode).length≤
        (B.bits.length+3)*(2*p.bits.length+3) := by
  exact large_prime_field_presentation_proof p hp B

