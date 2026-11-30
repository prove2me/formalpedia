-- Prove2me | solution 1 for HadwigerMader.exists_degree_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T19:53:16.376345+00:00
-- url     : https://prove2.me/submissions/3f0c30b4-b60c-49a8-afe5-a19abfc4c400

module
public import Mathlib
public import Definitions.hex_de.hex_b1.Def_CliqueMinorsLib_Minors
public import Definitions.hex_94.hex_ea.Def_CliqueMinorsLib_MaderFive
public import Definitions.hex_2c.hex_c3.Def_HadwigerMader_Solution
public import Theorems.hex_a7.hex_cf.Thm_HadwigerMader_isMinor_iff_lib
public import Theorems.hex_31.hex_b2.Thm_CliqueMinors_exists_degree_le_two


set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open HadwigerMader
variable {V W : Type*}
namespace HadwigerMader
theorem _root_.solution [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ¬ IsMinor (⊤ : SimpleGraph (Fin 4)) G) : ∃ v, G.degree v ≤ 2 :=
  CliqueMinors.exists_degree_le_two G (fun h' => h ((isMinor_iff_lib _ G).2 h'))
end HadwigerMader
