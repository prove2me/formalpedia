-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.HAt.exists_int_isDia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:47:06.08813+00:00
-- url     : https://prove2.me/submissions/2a71c5dc-c4e7-4762-9e13-97cc1c325307

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_43.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiamondElementsStepLevels
import Theorems.hex_85.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_is_diamond_of_local_diamond
import Theorems.hex_08.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_diamond_of_split_idempotent
import Theorems.hex_34.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_splitAtT_of_tied
import Theorems.hex_6e.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_unit_lift_int_prime_field
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.HAt
namespace GlobalTheory.Mem.Col2.HAt
theorem _root_.solution {D : D7} {u : D.what₂.Word} (A : AtTTied u) (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ) :
    ∃ k : ℤ, (k : (D.mem u).A.Fv v) = a ∧
      ∀ {n f : ℕ} {J : Matrix (Fin n) (Fin n) D.host.E} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
        (S : StepLevel D.host.F D.host.E (sigD D) J (D.mem u).A.T f bad), ∃ δ, IsDia S (A.eV v).1 (A.eV v).2 k δ := by
  obtain ⟨k, hk, hkT⟩ := Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.unit_lift_int_prime_field (D.mem u).A.T_prime ((D.mem u).A.card_Fv v) a
  obtain ⟨e, he, hee, hσ⟩ := Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.splitAtT_of_tied A v
  exact ⟨k, hk, fun S => Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.is_diamond_of_local_diamond S _ _ k
    (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_diamond_of_split_idempotent S _ _ (D.mem u).A.T_prime k hkT e he hee hσ)⟩
end GlobalTheory.Mem.Col2.HAt
