-- Prove2me | solution 1 for UpperTheory.V.Th.AnnihilatorQuotientFinite.frobS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:18:27.941009+00:00
-- url     : https://prove2.me/submissions/fc4503de-a9df-49c8-975f-ce2f6abe5fe7

import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Definitions.hex_38.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_HidaOrdinaryHecke_HeckePolCoeffMem
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_83.hex_60.Thm_GlobalTheory_GalOfCusp_IsAttached_frob
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d4.hex_df.Thm_GlobalTheory_PrincipalCompletion_dense
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.HV (Coef)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 800000
namespace UpperTheory.V.Th.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (l : ℕ) [Fact l.Prime] (n : ℕ) (c : Coef l) (H : HSet L Ω l n c), H.Ax →
    ∀ (A : Type) [CommRing A] [Algebra c.O A] [IsLocalRing A] (θ : H.X.I.T →* Aˣ) (a : H.Op → c.O) (K : H.Lev) [Fact (CommOn (H.MK θ a K) (H.op A))] (I : Ideal (H.TK θ a K)) (D : W.GDet n (H.TK θ a K) H.Gq) (ψ : ∀ v, Fin n → Dec (F := L) (H.pl v) →* (H.TK θ a K)ˣ), H.IsUniv θ a K I D ψ →
    ∀ (i : ℕ) (g : H.Gq) (N : ℕ), ∃ s ∈ Algebra.adjoin c.O (Set.range fun p : H.Wp × Fin n => H.gen θ a K (.inl p)), D.lam i (MonoidAlgebra.single g 1) - s ∈ I ^ N := by
  intro L Ω _ _ _ _ _ l _ n c H hAx A _ _ _ θ a K _ I D ψ hU i g N
  have hlc := hU.cont i N
  obtain ⟨x, ⟨w, hw, B, σ, hB, hσ, rfl⟩, hxU⟩ :=
    hAx.dense.exists_mem_open (hlc.isOpen_fiber _) ⟨g, Set.mem_singleton _⟩
  refine ⟨D.lam i (MonoidAlgebra.single (H.prj σ⁻¹) 1), ?_, ?_⟩
  · have hf := hU.frob ⟨w, hw⟩ B σ hB hσ
    set_option synthInstance.maxHeartbeats 400000 in
    generalize hR : Algebra.adjoin c.O (Set.range fun p : H.Wp × Fin n => H.gen θ a K (.inl p)) = R
    have hgen : ∀ j, H.genW θ a K ⟨w, hw⟩ j ∈ R := by
      intro j
      subst hR
      unfold UpperTheory.V.Hi.HSet.genW
      split_ifs with h
      · exact Algebra.subset_adjoin ⟨(⟨w, hw⟩, _), rfl⟩
      · exact Subalgebra.one_mem _
    show (-1) ^ i * (D.chi _).coeff (n - i) ∈ R
    rw [hf]
    refine R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) _) ?_
    unfold UpperTheory.V.Hi.heckePol
    rw [Polynomial.finset_sum_coeff]
    refine R.sum_mem fun j _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · exact R.mul_mem (R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) _)
        (R.pow_mem (R.natCast_mem _) _)) (hgen j)
    · exact R.zero_mem
  · have h1 := Set.mem_singleton_iff.mp hxU
    exact Ideal.Quotient.eq.mp h1.symm
end UpperTheory.V.Th.AnnihilatorQuotientFinite
