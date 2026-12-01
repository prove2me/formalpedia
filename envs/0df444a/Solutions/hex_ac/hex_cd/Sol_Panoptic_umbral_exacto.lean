-- Prove2me | solution 1 for Panoptic.umbral_exacto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:10.745935+00:00
-- url     : https://prove2.me/submissions/e467908c-4a83-4969-9e17-50ef9c2d3083

import Definitions.hex_6c.hex_c1.Def_PanopticTecho
import Definitions.hex_94.hex_99.Def_PanopticUmbral
import Theorems.hex_e4.hex_ae.Thm_Panoptic_empata_con_dos_en_un_medio
import Theorems.hex_31.hex_de.Thm_Panoptic_empareja_a_lo_sumo_una


set_option autoImplicit true
open Panoptic
open Finset
namespace Panoptic
theorem _root_.solution :
    (∀ (P A B : Finset ℕ), Disjoint A B → (1 : ℝ) / 2 < iou P A → (1 : ℝ) / 2 < iou P B → False)
    ∧ ¬ (∀ (P A B : Finset ℕ), Disjoint A B → (1 : ℝ) / 2 ≤ iou P A → (1 : ℝ) / 2 ≤ iou P B → False) := by
  refine ⟨fun P A B hAB hA hB => empareja_a_lo_sumo_una P A B hAB hA hB, ?_⟩
  intro h
  obtain ⟨P, A, B, hAB, hA, hB⟩ := empata_con_dos_en_un_medio
  exact h P A B hAB hA hB
end Panoptic
