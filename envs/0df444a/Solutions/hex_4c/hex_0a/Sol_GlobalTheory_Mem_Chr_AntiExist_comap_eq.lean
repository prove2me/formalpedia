-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.AntiExist.comap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:43:20.64389+00:00
-- url     : https://prove2.me/submissions/e4bbdb93-7aa6-4ab8-be11-1df361712e98

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_1f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousInfIdele
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfTameLoc
import Definitions.hex_51.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameLocOfResidue
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_ad.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfRoot
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Theorems.hex_dc.hex_2c.Thm_GlobalTheory_Mem_Chr_AntiExist_conj_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_90.hex_e2.Thm_GlobalTheory_Mem_Chr_CMData_embedding_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.AntiExist
variable {L : Type} [Field L] [NumberField L]
variable {F : Type} [Field F] [NumberField F] [Algebra F L] {c : L ≃ₐ[F] L} {I : Type} {φ : I → L →+* ℂ}
namespace GlobalTheory.Mem.Chr.AntiExist
theorem _root_.solution (h : CMData F c φ) (w : InfinitePlace L) : w.comap (c.toRingEquiv.symm : L →+* L) = w := by
  ext x
  have e : c.toRingEquiv.symm x = c x := by
    apply c.toRingEquiv.injective
    rw [RingEquiv.apply_symm_apply]
    exact (conj_conj h x).symm
  show w (c.toRingEquiv.symm x) = w x
  rw [e, ← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, h.embedding_conj, Complex.norm_conj]
end GlobalTheory.Mem.Chr.AntiExist
