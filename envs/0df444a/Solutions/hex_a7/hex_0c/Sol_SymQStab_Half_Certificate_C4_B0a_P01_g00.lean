-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:30:00.435698+00:00
-- url     : https://prove2.me/submissions/614e49f2-3c52-4f4b-8bd6-9c45d2b20f28

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B0a_sub_21_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208599706835097938186907680768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 11700997 11739476) (.spT (.lf 10636759 10636759) (.lf 11689570 11728049))) (.lf 16001498 16001498)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_21_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208599706835097938186907680768, 0, true⟩ ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10614687 10614687) (.lf 11664691 11703210)) (.spT (.lf 10592728 10592728) (.lf 11647621 11686140))) (.lf 15960164 15960164)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_21_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20284426 20284426) (.lf 22363781 22491579)) (.spT (.lf 20245341 20245341) (.lf 22320187 22447985))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_21_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423208609378241654855220305330176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10570883 10570883) (.lf 11623485 11662239)) (.spT (.lf 10549149 10549149) (.lf 11600805 11639559))) (.lf 15919279 15919279)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_21_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208609378241654855220305330176, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10527527 10527527) (.lf 11581763 11622648)) (.spT (.lf 10506014 10506014) (.lf 11559176 11600060))) (.lf 15878836 15878836)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_21_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20206701 20206701) (.lf 22281778 22409293)) (.spT (.lf 20168500 20168500) (.lf 22249123 22376638))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_21_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208619049648211772253702979584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10484612 10484612) (.lf 11536544 11575582)) (.spT (.lf 10463317 10463317) (.lf 11519653 11558691))) (.lf 15838829 15838829)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_21_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208619049648211772253702979584, 0, true⟩ ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10442131 10442131) (.lf 11498538 11537636)) (.spT (.lf 10421051 10421051) (.lf 11476135 11515232))) (.lf 15799249 15799249)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_21_p8 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20130731 20130731) (.lf 22216446 22335118)) (.spT (.lf 20093386 20093386) (.lf 22183918 22302590))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_21_p9 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208628721054768689287100628992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10400078 10400078) (.lf 11452345 11493016)) (.spT (.lf 10379210 10379210) (.lf 11435601 11476273))) (.lf 15760092 15760092)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_21_p10 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208628721054768689287100628992, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10358446 10358446) (.lf 11409014 11448696)) (.spT (.lf 10337787 10337787) (.lf 11392351 11432033))) (.lf 15721349 15721349)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_21_p11 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20056460 20056460) (.lf 22151485 22267881)) (.spT (.lf 20019946 20019946) (.lf 22108305 22235496))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_21 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 11700997 11739476) (.spT (.lf 10636759 10636759) (.lf 11689570 11728049))) (.lf 16001498 16001498)) (.spT (.spC (.spT (.lf 10614687 10614687) (.lf 11664691 11703210)) (.spT (.lf 10592728 10592728) (.lf 11647621 11686140))) (.lf 15960164 15960164))) (.spC (.spT (.lf 20284426 20284426) (.lf 22363781 22491579)) (.spT (.lf 20245341 20245341) (.lf 22320187 22447985)))) (.spT (.spC (.spT (.spC (.spT (.lf 10570883 10570883) (.lf 11623485 11662239)) (.spT (.lf 10549149 10549149) (.lf 11600805 11639559))) (.lf 15919279 15919279)) (.spT (.spC (.spT (.lf 10527527 10527527) (.lf 11581763 11622648)) (.spT (.lf 10506014 10506014) (.lf 11559176 11600060))) (.lf 15878836 15878836))) (.spC (.spT (.lf 20206701 20206701) (.lf 22281778 22409293)) (.spT (.lf 20168500 20168500) (.lf 22249123 22376638))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10484612 10484612) (.lf 11536544 11575582)) (.spT (.lf 10463317 10463317) (.lf 11519653 11558691))) (.lf 15838829 15838829)) (.spT (.spC (.spT (.lf 10442131 10442131) (.lf 11498538 11537636)) (.spT (.lf 10421051 10421051) (.lf 11476135 11515232))) (.lf 15799249 15799249))) (.spC (.spT (.lf 20130731 20130731) (.lf 22216446 22335118)) (.spT (.lf 20093386 20093386) (.lf 22183918 22302590)))) (.spT (.spC (.spT (.spC (.spT (.lf 10400078 10400078) (.lf 11452345 11493016)) (.spT (.lf 10379210 10379210) (.lf 11435601 11476273))) (.lf 15760092 15760092)) (.spT (.spC (.spT (.lf 10358446 10358446) (.lf 11409014 11448696)) (.spT (.lf 10337787 10337787) (.lf 11392351 11432033))) (.lf 15721349 15721349))) (.spC (.spT (.lf 20056460 20056460) (.lf 22151485 22267881)) (.spT (.lf 20019946 20019946) (.lf 22108305 22235496)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208599706835097938186907680768, 0, true⟩) (by decide +kernel) c4_B0a_sub_21_p0 c4_B0a_sub_21_p1) c4_B0a_sub_21_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208609378241654855220305330176, 0, true⟩) (by decide +kernel) c4_B0a_sub_21_p3 c4_B0a_sub_21_p4) c4_B0a_sub_21_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208619049648211772253702979584, 0, true⟩) (by decide +kernel) c4_B0a_sub_21_p6 c4_B0a_sub_21_p7) c4_B0a_sub_21_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208628721054768689287100628992, 0, true⟩) (by decide +kernel) c4_B0a_sub_21_p9 c4_B0a_sub_21_p10) c4_B0a_sub_21_p11)))

private theorem c4_B0a_sub_22_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208638392461325606320498278400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10317230 10317230) (.lf 11375787 11415408)) (.spT (.lf 10296775 10296775) (.lf 11353633 11393254))) (.lf 15683016 15683016)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_22_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208638392461325606320498278400, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10276422 10276422) (.lf 11331415 11372141)) (.spT (.lf 10256169 10256169) (.lf 11309326 11350052))) (.lf 15645086 15645086)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_22_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19983838 19983838) (.lf 22076113 22202876)) (.spT (.lf 19948129 19948129) (.lf 22033121 22159885))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_22_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208648063867882523353895927808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10236016 10236016) (.lf 11291334 11332153)) (.spT (.lf 10215962 10215962) (.lf 11274810 11315629))) (.lf 15607553 15607553)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_22_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208648063867882523353895927808, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10196007 10196007) (.lf 11252794 11292601)) (.spT (.lf 10176150 10176150) (.lf 11230827 11270634))) (.lf 15570410 15570410)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_22_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19912813 19912813) (.lf 22005758 22129903)) (.spT (.lf 19877885 19877885) (.lf 21973539 22097684))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_22_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208657735274439440387293577216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10156389 10156389) (.lf 11212818 11253792)) (.spT (.lf 10136725 10136725) (.lf 11190918 11237367))) (.lf 15533652 15533652)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_22_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208657735274439440387293577216, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10117156 10117156) (.lf 11174573 11214542)) (.spT (.lf 10097682 10097682) (.lf 11158188 11198157))) (.lf 15497274 15497274)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_22_p8 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19843338 19843338) (.lf 21932965 22056924)) (.spT (.lf 19809167 19809167) (.lf 21911546 22024795))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_22_p9 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208667406680996357420691226624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10078302 10078302) (.lf 11137180 11181532)) (.spT (.lf 10059016 10059016) (.lf 11120913 11159844))) (.lf 15461269 15461269)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_22_p10 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208667406680996357420691226624, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10039822 10039822) (.lf 11099240 11139248)) (.spT (.lf 10020720 10020720) (.lf 11077615 11117622))) (.lf 15425633 15425633)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_22_p11 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19775367 19775367) (.lf 21879454 21994663)) (.spT (.lf 19741931 19741931) (.lf 21836762 21962645))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_22 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10317230 10317230) (.lf 11375787 11415408)) (.spT (.lf 10296775 10296775) (.lf 11353633 11393254))) (.lf 15683016 15683016)) (.spT (.spC (.spT (.lf 10276422 10276422) (.lf 11331415 11372141)) (.spT (.lf 10256169 10256169) (.lf 11309326 11350052))) (.lf 15645086 15645086))) (.spC (.spT (.lf 19983838 19983838) (.lf 22076113 22202876)) (.spT (.lf 19948129 19948129) (.lf 22033121 22159885)))) (.spT (.spC (.spT (.spC (.spT (.lf 10236016 10236016) (.lf 11291334 11332153)) (.spT (.lf 10215962 10215962) (.lf 11274810 11315629))) (.lf 15607553 15607553)) (.spT (.spC (.spT (.lf 10196007 10196007) (.lf 11252794 11292601)) (.spT (.lf 10176150 10176150) (.lf 11230827 11270634))) (.lf 15570410 15570410))) (.spC (.spT (.lf 19912813 19912813) (.lf 22005758 22129903)) (.spT (.lf 19877885 19877885) (.lf 21973539 22097684))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10156389 10156389) (.lf 11212818 11253792)) (.spT (.lf 10136725 10136725) (.lf 11190918 11237367))) (.lf 15533652 15533652)) (.spT (.spC (.spT (.lf 10117156 10117156) (.lf 11174573 11214542)) (.spT (.lf 10097682 10097682) (.lf 11158188 11198157))) (.lf 15497274 15497274))) (.spC (.spT (.lf 19843338 19843338) (.lf 21932965 22056924)) (.spT (.lf 19809167 19809167) (.lf 21911546 22024795)))) (.spT (.spC (.spT (.spC (.spT (.lf 10078302 10078302) (.lf 11137180 11181532)) (.spT (.lf 10059016 10059016) (.lf 11120913 11159844))) (.lf 15461269 15461269)) (.spT (.spC (.spT (.lf 10039822 10039822) (.lf 11099240 11139248)) (.spT (.lf 10020720 10020720) (.lf 11077615 11117622))) (.lf 15425633 15425633))) (.spC (.spT (.lf 19775367 19775367) (.lf 21879454 21994663)) (.spT (.lf 19741931 19741931) (.lf 21836762 21962645)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208638392461325606320498278400, 0, true⟩) (by decide +kernel) c4_B0a_sub_22_p0 c4_B0a_sub_22_p1) c4_B0a_sub_22_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208648063867882523353895927808, 0, true⟩) (by decide +kernel) c4_B0a_sub_22_p3 c4_B0a_sub_22_p4) c4_B0a_sub_22_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208657735274439440387293577216, 0, true⟩) (by decide +kernel) c4_B0a_sub_22_p6 c4_B0a_sub_22_p7) c4_B0a_sub_22_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208667406680996357420691226624, 0, true⟩) (by decide +kernel) c4_B0a_sub_22_p9 c4_B0a_sub_22_p10) c4_B0a_sub_22_p11)))

private theorem c4_B0a_sub_23_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208677078087553274454088876032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10001710 10001710) (.lf 11061701 11101273)) (.spT (.lf 9982791 9982791) (.lf 11040138 11079710))) (.lf 15390359 15390359)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_23_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208677078087553274454088876032, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9963962 9963962) (.lf 11023979 11063564)) (.spT (.lf 9945222 9945222) (.lf 11007847 11047432))) (.lf 15355443 15355443)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_23_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19708855 19708855) (.lf 21807726 21931661)) (.spT (.lf 19676132 19676132) (.lf 21775796 21899731))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_23_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208686749494110191487486525440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9926572 9926572) (.lf 10986373 11026107)) (.spT (.lf 9908009 9908009) (.lf 10970288 11010022))) (.lf 15320879 15320879)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_23_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208686749494110191487486525440, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9889534 9889534) (.lf 10948840 10988590)) (.spT (.lf 9871146 9871146) (.lf 10932802 10972552))) (.lf 15286663 15286663)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_23_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19643759 19643759) (.lf 21746135 21859294)) (.spT (.lf 19611730 19611730) (.lf 21724899 21838057))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_23_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208696420900667108520884174848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9852844 9852844) (.lf 10916954 10953594)) (.spT (.lf 9834628 9834628) (.lf 10900954 10937595))) (.lf 15252789 15252789)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_23_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208696420900667108520884174848, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9816497 9816497) (.lf 10876531 10913247)) (.spT (.lf 9798451 9798451) (.lf 10860645 10897361))) (.lf 15219252 15219252)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_23_p8 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19580039 19580039) (.lf 21682477 21797606)) (.spT (.lf 19548683 19548683) (.lf 21661313 21776442))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_23_p9 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208706092307224025554281824256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9780488 9780488) (.lf 10846467 10881217)) (.spT (.lf 9762609 9762609) (.lf 10825345 10865375))) (.lf 15186048 15186048)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_23_p10 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208706092307224025554281824256, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9744813 9744813) (.lf 10809503 10849546)) (.spT (.lf 9727098 9727098) (.lf 10788432 10828475))) (.lf 15153172 15153172)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_23_p11 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19517656 19517656) (.lf 21621187 21744622)) (.spT (.lf 19486953 19486953) (.lf 21600073 21712950))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_23 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10001710 10001710) (.lf 11061701 11101273)) (.spT (.lf 9982791 9982791) (.lf 11040138 11079710))) (.lf 15390359 15390359)) (.spT (.spC (.spT (.lf 9963962 9963962) (.lf 11023979 11063564)) (.spT (.lf 9945222 9945222) (.lf 11007847 11047432))) (.lf 15355443 15355443))) (.spC (.spT (.lf 19708855 19708855) (.lf 21807726 21931661)) (.spT (.lf 19676132 19676132) (.lf 21775796 21899731)))) (.spT (.spC (.spT (.spC (.spT (.lf 9926572 9926572) (.lf 10986373 11026107)) (.spT (.lf 9908009 9908009) (.lf 10970288 11010022))) (.lf 15320879 15320879)) (.spT (.spC (.spT (.lf 9889534 9889534) (.lf 10948840 10988590)) (.spT (.lf 9871146 9871146) (.lf 10932802 10972552))) (.lf 15286663 15286663))) (.spC (.spT (.lf 19643759 19643759) (.lf 21746135 21859294)) (.spT (.lf 19611730 19611730) (.lf 21724899 21838057))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9852844 9852844) (.lf 10916954 10953594)) (.spT (.lf 9834628 9834628) (.lf 10900954 10937595))) (.lf 15252789 15252789)) (.spT (.spC (.spT (.lf 9816497 9816497) (.lf 10876531 10913247)) (.spT (.lf 9798451 9798451) (.lf 10860645 10897361))) (.lf 15219252 15219252))) (.spC (.spT (.lf 19580039 19580039) (.lf 21682477 21797606)) (.spT (.lf 19548683 19548683) (.lf 21661313 21776442)))) (.spT (.spC (.spT (.spC (.spT (.lf 9780488 9780488) (.lf 10846467 10881217)) (.spT (.lf 9762609 9762609) (.lf 10825345 10865375))) (.lf 15186048 15186048)) (.spT (.spC (.spT (.lf 9744813 9744813) (.lf 10809503 10849546)) (.spT (.lf 9727098 9727098) (.lf 10788432 10828475))) (.lf 15153172 15153172))) (.spC (.spT (.lf 19517656 19517656) (.lf 21621187 21744622)) (.spT (.lf 19486953 19486953) (.lf 21600073 21712950)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208677078087553274454088876032, 0, true⟩) (by decide +kernel) c4_B0a_sub_23_p0 c4_B0a_sub_23_p1) c4_B0a_sub_23_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208686749494110191487486525440, 0, true⟩) (by decide +kernel) c4_B0a_sub_23_p3 c4_B0a_sub_23_p4) c4_B0a_sub_23_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208696420900667108520884174848, 0, true⟩) (by decide +kernel) c4_B0a_sub_23_p6 c4_B0a_sub_23_p7) c4_B0a_sub_23_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208706092307224025554281824256, 0, true⟩) (by decide +kernel) c4_B0a_sub_23_p9 c4_B0a_sub_23_p10) c4_B0a_sub_23_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 11700997 11739476) (.spT (.lf 10636759 10636759) (.lf 11689570 11728049))) (.lf 16001498 16001498)) (.spT (.spC (.spT (.lf 10614687 10614687) (.lf 11664691 11703210)) (.spT (.lf 10592728 10592728) (.lf 11647621 11686140))) (.lf 15960164 15960164))) (.spC (.spT (.lf 20284426 20284426) (.lf 22363781 22491579)) (.spT (.lf 20245341 20245341) (.lf 22320187 22447985)))) (.spT (.spC (.spT (.spC (.spT (.lf 10570883 10570883) (.lf 11623485 11662239)) (.spT (.lf 10549149 10549149) (.lf 11600805 11639559))) (.lf 15919279 15919279)) (.spT (.spC (.spT (.lf 10527527 10527527) (.lf 11581763 11622648)) (.spT (.lf 10506014 10506014) (.lf 11559176 11600060))) (.lf 15878836 15878836))) (.spC (.spT (.lf 20206701 20206701) (.lf 22281778 22409293)) (.spT (.lf 20168500 20168500) (.lf 22249123 22376638))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10484612 10484612) (.lf 11536544 11575582)) (.spT (.lf 10463317 10463317) (.lf 11519653 11558691))) (.lf 15838829 15838829)) (.spT (.spC (.spT (.lf 10442131 10442131) (.lf 11498538 11537636)) (.spT (.lf 10421051 10421051) (.lf 11476135 11515232))) (.lf 15799249 15799249))) (.spC (.spT (.lf 20130731 20130731) (.lf 22216446 22335118)) (.spT (.lf 20093386 20093386) (.lf 22183918 22302590)))) (.spT (.spC (.spT (.spC (.spT (.lf 10400078 10400078) (.lf 11452345 11493016)) (.spT (.lf 10379210 10379210) (.lf 11435601 11476273))) (.lf 15760092 15760092)) (.spT (.spC (.spT (.lf 10358446 10358446) (.lf 11409014 11448696)) (.spT (.lf 10337787 10337787) (.lf 11392351 11432033))) (.lf 15721349 15721349))) (.spC (.spT (.lf 20056460 20056460) (.lf 22151485 22267881)) (.spT (.lf 20019946 20019946) (.lf 22108305 22235496)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10317230 10317230) (.lf 11375787 11415408)) (.spT (.lf 10296775 10296775) (.lf 11353633 11393254))) (.lf 15683016 15683016)) (.spT (.spC (.spT (.lf 10276422 10276422) (.lf 11331415 11372141)) (.spT (.lf 10256169 10256169) (.lf 11309326 11350052))) (.lf 15645086 15645086))) (.spC (.spT (.lf 19983838 19983838) (.lf 22076113 22202876)) (.spT (.lf 19948129 19948129) (.lf 22033121 22159885)))) (.spT (.spC (.spT (.spC (.spT (.lf 10236016 10236016) (.lf 11291334 11332153)) (.spT (.lf 10215962 10215962) (.lf 11274810 11315629))) (.lf 15607553 15607553)) (.spT (.spC (.spT (.lf 10196007 10196007) (.lf 11252794 11292601)) (.spT (.lf 10176150 10176150) (.lf 11230827 11270634))) (.lf 15570410 15570410))) (.spC (.spT (.lf 19912813 19912813) (.lf 22005758 22129903)) (.spT (.lf 19877885 19877885) (.lf 21973539 22097684))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10156389 10156389) (.lf 11212818 11253792)) (.spT (.lf 10136725 10136725) (.lf 11190918 11237367))) (.lf 15533652 15533652)) (.spT (.spC (.spT (.lf 10117156 10117156) (.lf 11174573 11214542)) (.spT (.lf 10097682 10097682) (.lf 11158188 11198157))) (.lf 15497274 15497274))) (.spC (.spT (.lf 19843338 19843338) (.lf 21932965 22056924)) (.spT (.lf 19809167 19809167) (.lf 21911546 22024795)))) (.spT (.spC (.spT (.spC (.spT (.lf 10078302 10078302) (.lf 11137180 11181532)) (.spT (.lf 10059016 10059016) (.lf 11120913 11159844))) (.lf 15461269 15461269)) (.spT (.spC (.spT (.lf 10039822 10039822) (.lf 11099240 11139248)) (.spT (.lf 10020720 10020720) (.lf 11077615 11117622))) (.lf 15425633 15425633))) (.spC (.spT (.lf 19775367 19775367) (.lf 21879454 21994663)) (.spT (.lf 19741931 19741931) (.lf 21836762 21962645)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10001710 10001710) (.lf 11061701 11101273)) (.spT (.lf 9982791 9982791) (.lf 11040138 11079710))) (.lf 15390359 15390359)) (.spT (.spC (.spT (.lf 9963962 9963962) (.lf 11023979 11063564)) (.spT (.lf 9945222 9945222) (.lf 11007847 11047432))) (.lf 15355443 15355443))) (.spC (.spT (.lf 19708855 19708855) (.lf 21807726 21931661)) (.spT (.lf 19676132 19676132) (.lf 21775796 21899731)))) (.spT (.spC (.spT (.spC (.spT (.lf 9926572 9926572) (.lf 10986373 11026107)) (.spT (.lf 9908009 9908009) (.lf 10970288 11010022))) (.lf 15320879 15320879)) (.spT (.spC (.spT (.lf 9889534 9889534) (.lf 10948840 10988590)) (.spT (.lf 9871146 9871146) (.lf 10932802 10972552))) (.lf 15286663 15286663))) (.spC (.spT (.lf 19643759 19643759) (.lf 21746135 21859294)) (.spT (.lf 19611730 19611730) (.lf 21724899 21838057))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9852844 9852844) (.lf 10916954 10953594)) (.spT (.lf 9834628 9834628) (.lf 10900954 10937595))) (.lf 15252789 15252789)) (.spT (.spC (.spT (.lf 9816497 9816497) (.lf 10876531 10913247)) (.spT (.lf 9798451 9798451) (.lf 10860645 10897361))) (.lf 15219252 15219252))) (.spC (.spT (.lf 19580039 19580039) (.lf 21682477 21797606)) (.spT (.lf 19548683 19548683) (.lf 21661313 21776442)))) (.spT (.spC (.spT (.spC (.spT (.lf 9780488 9780488) (.lf 10846467 10881217)) (.spT (.lf 9762609 9762609) (.lf 10825345 10865375))) (.lf 15186048 15186048)) (.spT (.spC (.spT (.lf 9744813 9744813) (.lf 10809503 10849546)) (.spT (.lf 9727098 9727098) (.lf 10788432 10828475))) (.lf 15153172 15153172))) (.spC (.spT (.lf 19517656 19517656) (.lf 21621187 21744622)) (.spT (.lf 19486953 19486953) (.lf 21600073 21712950)))))) = true) :=
  ⟨c4_B0a_sub_21, c4_B0a_sub_22, c4_B0a_sub_23⟩
