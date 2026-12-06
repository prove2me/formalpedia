-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.stabLF_of_fv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:36:36.863707+00:00
-- url     : https://prove2.me/submissions/da8e14ce-81e8-426e-9fd1-4fdf517b73e8

import Definitions.hex_4d.hex_a0.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_PrVTensInt
import Definitions.hex_d6.hex_45.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FiniteAdeleRingNontrivial
import Definitions.hex_d5.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_AdelicLocalLattice
import Definitions.hex_a8.hex_34.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapPropertiesOfSymmetricForms
import Theorems.hex_ae.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_Br_adelic_local_lattice
import Theorems.hex_45.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_Br_latLocGlob
import Theorems.hex_65.hex_84.Thm_Formalism_L2_GlobalTheoryTheory_Br_stabLF_of
import Theorems.hex_02.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_Br_stab_lat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
theorem solution (Tf : FormsTiedSym D u Ch chOf) (hF : FvStab Tf) : StabLF Tf := by
  exact stabLF_of Tf (fun c γ hγ => ⟨stab_lat Tf latLocGlob adelic_local_lattice c γ hγ, hF c γ hγ⟩)
