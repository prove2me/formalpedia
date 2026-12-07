-- Prove2me | solution 2 for OAI.ConcreteTraceCRT.coordinateSubring_eq_traceSubring
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:31:07.500311+00:00
-- url     : https://prove2.me/submissions/e6eedc7c-ed98-4524-898a-f40d44c20c14

import Definitions.hex_3c.hex_d4.Def_OAI_NumberTheory_DirichletL_ChineseRemainder_AdditiveCharacters
import Definitions.hex_3e.hex_a6.Def_OAI_NumberTheory_DirichletL_GaussSum_FiniteFourier
import Definitions.hex_78.hex_2d.Def_OAI_NumberTheory_DirichletL_GaussSum_ChineseRemainder
import Definitions.hex_47.hex_21.Def_OAI_NumberTheory_DirichletL_Arithmetic_EisensteinEmbedding
set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open OAI.ConcreteTraceCRT
open EisensteinEmbedding IdealGaussCRT
theorem solution :
    coordinateSubring = ShortDraftTrace.eisensteinSubring := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
