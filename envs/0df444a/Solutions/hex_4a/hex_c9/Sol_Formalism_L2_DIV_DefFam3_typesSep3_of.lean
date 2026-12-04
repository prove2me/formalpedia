-- Prove2me | solution 1 for Formalism.L2.DIV.DefFam3.typesSep3_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:38:20.438491+00:00
-- url     : https://prove2.me/submissions/de8e7961-3a95-4840-bc33-e4bde1ebb072

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_a2.hex_df.Thm_Formalism_L2_DIV_InertDat3_diffAt_of_mem_ixFin3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.DefFam3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 I0 Ty T J : Type} [Fintype J] (F3 : DefFam3 K G Pl0 I0 Ty T J)
namespace Formalism.L2.DIV.DefFam3
theorem _root_.solution (hc : Col.PairComm (F3.F.R F3.F.μ0).op) (hsep2 : F3.F.TypesSep) (hI : F3.TrISep) :
    F3.TypesSep3 := by
  unfold DefFam3.TypesSep3
  intro p hp p' hp' hne j
  rcases (F3.RI F3.F.μ0).diffAt_of_mem_ixFin3 hp hp' hne with ⟨P, hP⟩ | ⟨k, hk⟩
  · have h1 : p.1 ≠ p'.1 := fun e => hP (congrFun e _)
    obtain ⟨P', hP'⟩ := hsep2 p.1 ((F3.RI F3.F.μ0).mem_ixFin_fst hc hp) p'.1
      ((F3.RI F3.F.μ0).mem_ixFin_fst hc hp') h1 j
    exact Or.inl ⟨P', hP'⟩
  · exact Or.inr (hI j p hp p' hp' ⟨k, hk⟩)
end Formalism.L2.DIV.DefFam3
