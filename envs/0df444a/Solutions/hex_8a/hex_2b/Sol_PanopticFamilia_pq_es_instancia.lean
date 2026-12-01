-- Prove2me | solution 1 for PanopticFamilia.pq_es_instancia
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:11:41.152123+00:00
-- url     : https://prove2.me/submissions/b99f4451-6f33-413b-b2d3-56657e5dad3f

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_3e.hex_d8.Def_PanopticFamilia
import Theorems.hex_c4.hex_07.Thm_PanopticFamilia_m_def

set_option autoImplicit true
open PanopticFamilia
namespace PanopticFamilia
theorem _root_.solution (s : ℝ) (n fp fn : ℕ) :
    Panoptic.pq s n fp fn = m (1/2) (1/2) s n fp fn := by
  rw [Panoptic.pq, m_def]
  unfold den
  congr 1
  ring
end PanopticFamilia
