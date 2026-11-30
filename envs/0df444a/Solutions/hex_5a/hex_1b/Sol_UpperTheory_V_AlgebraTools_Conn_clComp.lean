-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Conn.clComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:16:48.087323+00:00
-- url     : https://prove2.me/submissions/970671eb-a42d-415d-b2be-c76fae48bf66

import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Mathlib
import Definitions.hex_4f.hex_7e.Def_ReciprocityTheory_CommutativeAlgebra_ChainConnInDim
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
import Definitions.hex_dd.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_IsWeaklyRegularPairModOneLeft
import Definitions.hex_4a.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_Cohen
import Definitions.hex_aa.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_CompDim
import Definitions.hex_26.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_ClComp
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_c2.hex_f5.Thm_UpperTheory_V_AlgebraTools_Conn_cohen
import Theorems.hex_fa.hex_45.Thm_UpperTheory_V_AlgebraTools_Conn_compDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
open IsLocalRing UpperTheory.V.AlgebraTools.Conn
private theorem dim_le_nil {R : Type} [CommRing R] :
    ringKrullDim R ≤ ringKrullDim (R ⧸ nilradical R) := by
  rw [ringKrullDim_quotient]
  have h : PrimeSpectrum.zeroLocus (nilradical R : Set R) = Set.univ := by
    ext p
    simp only [Set.mem_univ, iff_true, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    exact nilradical_le_prime p.asIdeal
  rw [h]
  exact le_of_eq (Order.krullDim_eq_of_orderIso OrderIso.Set.univ).symm
end

set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools.Conn
namespace UpperTheory.V.AlgebraTools.Conn
theorem _root_.solution :
    ∀ {O R : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
      [CommRing R] [IsLocalRing R] [Algebra O R] [IrreducibleSpace (PrimeSpectrum R)], UpperTheory.V.CA.IsCL O R → ∀ (a q : Ideal R) (h : ℕ),
      ReciprocityTheory.CA.AraLE a h → q ∈ a.minimalPrimes → ringKrullDim R ≤ ringKrullDim (R ⧸ q) + h := by
  intro O R _ _ _ _ _ _ _ _ hR a q h ha hq
  haveI := hR.noeth
  obtain ⟨s, hs, hrad⟩ := ha
  have hnil : (nilradical R).IsPrime := by
    have hirr : IsIrreducible (PrimeSpectrum.zeroLocus ((⊥ : Ideal R) : Set R)) := by
      rw [Submodule.bot_coe, PrimeSpectrum.zeroLocus_singleton_zero]
      exact IrreducibleSpace.isIrreducible_univ _
    exact (PrimeSpectrum.isIrreducible_zeroLocus_iff ⊥).mp hirr
  have hsup : (nilradical R ⊔ Ideal.span (s : Set R)).radical = a.radical := by
    rw [Ideal.radical_sup, nilradical, Ideal.radical_idem, ← Ideal.radical_sup, Submodule.zero_eq_bot,
      bot_sup_eq, hrad]
  have hq' : q ∈ (nilradical R ⊔ Ideal.span (s : Set R)).minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hsup, Ideal.radical_minimalPrimes]
    exact hq
  calc ringKrullDim R ≤ ringKrullDim (R ⧸ nilradical R) := dim_le_nil
    _ ≤ ringKrullDim (R ⧸ q) + s.card := compDim (cohen hR) _ q s hnil hq'
    _ ≤ ringKrullDim (R ⧸ q) + h := by
      gcongr
end UpperTheory.V.AlgebraTools.Conn
