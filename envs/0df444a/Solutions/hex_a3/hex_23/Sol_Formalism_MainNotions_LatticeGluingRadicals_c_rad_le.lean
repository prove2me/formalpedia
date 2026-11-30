-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.c_rad_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:07:06.255192+00:00
-- url     : https://prove2.me/submissions/cbc58609-eef6-457f-a6bd-5489e0a006f1

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
variable (Λ : Submodule (𝓞 E) S.V) (g : ℕ)
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (p q : V → (V →ₗ[E] E)) (hpq : ∀ x y, p x y = 0 ↔ q y x = 0) (A B : Submodule E V) :
    finrank E B + finrank E (A ⊓ ⨅ y ∈ B, LinearMap.ker (q y) : Submodule E V) ≤
      finrank E A + finrank E (B ⊓ ⨅ x ∈ A, LinearMap.ker (p x) : Submodule E V) := by
  classical
  set LA : Submodule E V := A ⊓ ⨅ y ∈ B, LinearMap.ker (q y) with hLA
  set RB : Submodule E V := B ⊓ ⨅ x ∈ A, LinearMap.ker (p x) with hRB
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LA.comap A.subtype)
  have hdim := Submodule.finrank_add_eq_of_isCompl hC
  have hLAdim : finrank E (LA.comap A.subtype) = finrank E LA := by
    have h := Submodule.finrank_map_subtype_eq A (LA.comap A.subtype)
    rw [Submodule.map_comap_subtype, inf_eq_right.2 (inf_le_left : LA ≤ A)] at h
    exact h.symm
  let b := Module.finBasis E C
  let φ : V →ₗ[E] (Fin (finrank E C) → E) := LinearMap.pi (fun i => p ((b i : A) : V))
  let ψ : B →ₗ[E] (Fin (finrank E C) → E) := φ.domRestrict B
  have hker : (LinearMap.ker ψ).map B.subtype ≤ RB := by
    rintro _ ⟨⟨y, hy⟩, hyk, rfl⟩
    refine ⟨hy, ?_⟩
    refine (Submodule.mem_iInf _).2 fun x => (Submodule.mem_iInf _).2 fun hx =>
      LinearMap.mem_ker.2 ?_
    show p x y = 0
    rw [hpq]
    have hyi : ∀ i, q y ((b i : A) : V) = 0 := by
      intro i
      rw [← hpq]
      exact congrFun (LinearMap.mem_ker.1 hyk) i
    have hCk : C ≤ (LinearMap.ker (q y)).comap A.subtype := by
      intro c hc
      have hc' : (⟨c, hc⟩ : C) = ∑ i, b.repr ⟨c, hc⟩ i • b i := (b.sum_repr _).symm
      have hc'' : (c : V) = ∑ i, b.repr ⟨c, hc⟩ i • ((b i : A) : V) := by
        calc (c : V) = (((⟨c, hc⟩ : C) : A) : V) := rfl
          _ = (((∑ i, b.repr ⟨c, hc⟩ i • b i : C) : A) : V) := by rw [b.sum_repr]
          _ = ∑ i, b.repr ⟨c, hc⟩ i • ((b i : A) : V) := by
            simp only [Submodule.coe_sum, Submodule.coe_smul]
      show q y (c : V) = 0
      rw [hc'', map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hyi i]
    have hLk : LA.comap A.subtype ≤ (LinearMap.ker (q y)).comap A.subtype := by
      intro a ha
      have h2 : (a : V) ∈ ⨅ y ∈ B, LinearMap.ker (q y) := (Submodule.mem_inf.1 ha).2
      simp only [Submodule.mem_iInf] at h2
      exact h2 y hy
    have htop : (⊤ : Submodule E A) ≤ (LinearMap.ker (q y)).comap A.subtype := by
      rw [← hC.sup_eq_top]
      exact sup_le hLk hCk
    exact htop (Submodule.mem_top : (⟨x, hx⟩ : A) ∈ ⊤)
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  have h2 : finrank E (LinearMap.range ψ) ≤ finrank E C := by
    have := Submodule.finrank_le (LinearMap.range ψ)
    simpa using this
  have h3 : finrank E (LinearMap.ker ψ) ≤ finrank E RB := by
    rw [← Submodule.finrank_map_subtype_eq B (LinearMap.ker ψ)]
    exact Submodule.finrank_mono hker
  omega
end Formalism.MainNotions.LatticeGluingRadicals
