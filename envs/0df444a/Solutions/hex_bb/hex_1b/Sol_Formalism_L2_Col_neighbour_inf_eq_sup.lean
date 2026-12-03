-- Prove2me | solution 1 for Formalism.L2.Col.neighbour_inf_eq_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:10:01.690217+00:00
-- url     : https://prove2.me/submissions/01faeb95-ca62-47ac-ac58-8627be776625

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
import Theorems.hex_91.hex_4f.Thm_Formalism_L2_Col_mem_of_smul_mem_of_add_eq_one
import Theorems.hex_b7.hex_ed.Thm_Formalism_L2_Col_isHeckeNbr_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {P Q : HeightOneSpectrum (𝓞 E)} (hQP' : Q ≠ conjPrime₂ P) (hQbP : conjPrime₂ Q ≠ conjPrime₂ P) {i j : ℕ}
    {N e M : Submodule (𝓞 E) (Sp E n)} (h1 : IsHeckeNbr P.asIdeal i N e) (h2 : IsHeckeNbr Q.asIdeal j e M) :
    e ⊓ N = (M ⊓ N) ⊔ (conjPrime₂ P).asIdeal • N := by
  obtain ⟨-, hPbN, -⟩ := (isHeckeNbr_iff P i N e).1 h1
  obtain ⟨hQM, hQbe, -⟩ := (isHeckeNbr_iff Q j e M).1 h2
  apply le_antisymm
  · rintro y ⟨hye, hyN⟩
    obtain ⟨a, ha, b, hb, hab⟩ := exists_coprime hQbP
    refine mem_of_smul_mem_of_add_eq_one hab ?_ ?_
    · exact Submodule.mem_sup_left ⟨hQbe (Submodule.smul_mem_smul ha hye), N.smul_mem a hyN⟩
    · exact Submodule.mem_sup_right (Submodule.smul_mem_smul hb hyN)
  · refine sup_le ?_ (le_inf hPbN Submodule.smul_le_right)
    rintro x ⟨hxM, hxN⟩
    obtain ⟨a, ha, b, hb, hab⟩ := exists_coprime hQP'
    exact ⟨mem_of_smul_mem_of_add_eq_one hab (hQM (Submodule.smul_mem_smul ha hxM)) (hPbN (Submodule.smul_mem_smul hb hxN)), hxN⟩
end Formalism.L2.Col
