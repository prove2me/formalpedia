-- Prove2me | solution 1 for GlobalTheory.GenericUnitary.isComplementaryProduct_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:11:24.125616+00:00
-- url     : https://prove2.me/submissions/d863431a-39db-46cf-9e57-842cedbfac86

import Mathlib
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_cd.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsComplementaryProductAbsPow_fc185338c5a132da
import Theorems.hex_1a.hex_c6.Thm_GlobalTheory_GenericUnitary_IsComplementaryProduct_isUnitarisable_one
import Theorems.hex_08.hex_97.Thm_GlobalTheory_GenericUnitary_isCuspidal_of_isSmooth_one
import Theorems.hex_92.hex_cb.Thm_GlobalTheory_GenericUnitary_isComplementaryProduct_of_isCuspidal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open GlobalTheory GlobalTheory.GenericUnitary
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.GenericUnitary
theorem _root_.solution {π : Representation ℂ (GL (Fin 1) k) V} (hs : IsSmooth π)
    (hi : π.IsIrreducible) : IsComplementaryProduct π ↔ IsUnitarisable π :=
  ⟨IsComplementaryProduct.isUnitarisable_one,
    isComplementaryProduct_of_isCuspidal one_pos hi (isCuspidal_of_isSmooth_one hs)⟩
end GlobalTheory.GenericUnitary
