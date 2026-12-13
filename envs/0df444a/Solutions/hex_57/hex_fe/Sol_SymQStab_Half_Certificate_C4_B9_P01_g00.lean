-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:16:06.369063+00:00
-- url     : https://prove2.me/submissions/ed72a908-9cb3-4059-acf1-fd43c7f70dec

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

private theorem c4_B9_sub_36_p0 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 13405705 23538195) (.spT (.lf 11415796 19879118) (.lf 13405705 23440009))) (.lf 17509493 30651427)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p1 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11335703 19755146) (.lf 13372996 23359586)) (.spT (.lf 11255931 19626985) (.lf 13340363 23274740))) (.lf 17458246 30497685)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p2 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11223072 19554840) (.lf 13301419 23191947)) (.spT (.lf 11190160 19487492) (.lf 13262412 23113933))) (.lf 17390265 30327591)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p3 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11157408 19405417) (.lf 13223595 23021244)) (.spT (.lf 11135531 19334721) (.lf 13197667 22943458))) (.lf 17339366 30174896)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p4 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11097426 19271571) (.lf 13152505 22867959)) (.spT (.lf 11075836 19201802) (.lf 13126916 22791193))) (.lf 17288350 30039211)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p5 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11048811 19127538) (.lf 13094887 22708171)) (.spT (.lf 10965533 19016866) (.lf 13056635 22638042))) (.lf 17229374 29887559)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p6 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10938848 18949628) (.lf 13024861 22561992)) (.spT (.lf 10917483 18880366) (.lf 12999422 22485674))) (.lf 17187445 29736628)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p7 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10885561 18823171) (.lf 12961412 22417938)) (.spT (.lf 10864279 18754179) (.lf 12936072 22341918))) (.lf 17120438 29602612)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p8 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10782435 18641088) (.lf 12898614 22268823)) (.spT (.lf 10800990 18575948) (.lf 12860714 22193024))) (.lf 17070864 29470594)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p9 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10739085 18515070) (.lf 12846756 22128220)) (.spT (.lf 10707806 18450758) (.lf 12809338 22053384))) (.lf 17029227 29345685)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p10 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10686877 18396030) (.lf 12784302 21991615)) (.spT (.lf 10660888 18330158) (.lf 12753212 21916998))) (.lf 16979410 29212838)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p11 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10640084 18274184) (.lf 12728324 21854026)) (.spT (.lf 10614157 18214675) (.lf 12697310 21785794))) (.lf 16938017 29088659)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p12 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10593612 18061912) (.lf 12672733 21725123)) (.spT (.lf 10468998 18009002) (.lf 12641808 21663275))) (.lf 16888730 28957260)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p13 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10445003 17948872) (.lf 12612833 21594769)) (.spT (.lf 10424662 17894566) (.lf 12588271 21533363))) (.lf 16855777 28841923)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p14 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10404331 17838735) (.lf 12563720 21470435)) (.spT (.lf 10384050 17778465) (.lf 12539230 21403086))) (.lf 16806507 28727018)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_36_p15 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10358728 17729593) (.lf 12508652 21345375)) (.spT (.lf 10333425 17671207) (.lf 12478098 21278157))) (.lf 16773714 28612242)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_36 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 13405705 23538195) (.spT (.lf 11415796 19879118) (.lf 13405705 23440009))) (.lf 17509493 30651427)) (.spT (.spC (.spT (.lf 11335703 19755146) (.lf 13372996 23359586)) (.spT (.lf 11255931 19626985) (.lf 13340363 23274740))) (.lf 17458246 30497685))) (.spC (.spT (.spC (.spT (.lf 11223072 19554840) (.lf 13301419 23191947)) (.spT (.lf 11190160 19487492) (.lf 13262412 23113933))) (.lf 17390265 30327591)) (.spT (.spC (.spT (.lf 11157408 19405417) (.lf 13223595 23021244)) (.spT (.lf 11135531 19334721) (.lf 13197667 22943458))) (.lf 17339366 30174896)))) (.spC (.spC (.spT (.spC (.spT (.lf 11097426 19271571) (.lf 13152505 22867959)) (.spT (.lf 11075836 19201802) (.lf 13126916 22791193))) (.lf 17288350 30039211)) (.spT (.spC (.spT (.lf 11048811 19127538) (.lf 13094887 22708171)) (.spT (.lf 10965533 19016866) (.lf 13056635 22638042))) (.lf 17229374 29887559))) (.spC (.spT (.spC (.spT (.lf 10938848 18949628) (.lf 13024861 22561992)) (.spT (.lf 10917483 18880366) (.lf 12999422 22485674))) (.lf 17187445 29736628)) (.spT (.spC (.spT (.lf 10885561 18823171) (.lf 12961412 22417938)) (.spT (.lf 10864279 18754179) (.lf 12936072 22341918))) (.lf 17120438 29602612))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10782435 18641088) (.lf 12898614 22268823)) (.spT (.lf 10800990 18575948) (.lf 12860714 22193024))) (.lf 17070864 29470594)) (.spT (.spC (.spT (.lf 10739085 18515070) (.lf 12846756 22128220)) (.spT (.lf 10707806 18450758) (.lf 12809338 22053384))) (.lf 17029227 29345685))) (.spC (.spT (.spC (.spT (.lf 10686877 18396030) (.lf 12784302 21991615)) (.spT (.lf 10660888 18330158) (.lf 12753212 21916998))) (.lf 16979410 29212838)) (.spT (.spC (.spT (.lf 10640084 18274184) (.lf 12728324 21854026)) (.spT (.lf 10614157 18214675) (.lf 12697310 21785794))) (.lf 16938017 29088659)))) (.spC (.spC (.spT (.spC (.spT (.lf 10593612 18061912) (.lf 12672733 21725123)) (.spT (.lf 10468998 18009002) (.lf 12641808 21663275))) (.lf 16888730 28957260)) (.spT (.spC (.spT (.lf 10445003 17948872) (.lf 12612833 21594769)) (.spT (.lf 10424662 17894566) (.lf 12588271 21533363))) (.lf 16855777 28841923))) (.spC (.spT (.spC (.spT (.lf 10404331 17838735) (.lf 12563720 21470435)) (.spT (.lf 10384050 17778465) (.lf 12539230 21403086))) (.lf 16806507 28727018)) (.spT (.spC (.spT (.lf 10358728 17729593) (.lf 12508652 21345375)) (.spT (.lf 10333425 17671207) (.lf 12478098 21278157))) (.lf 16773714 28612242)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩) (by decide +kernel) c4_B9_sub_36_p0 c4_B9_sub_36_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩) (by decide +kernel) c4_B9_sub_36_p2 c4_B9_sub_36_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) c4_B9_sub_36_p4 c4_B9_sub_36_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) c4_B9_sub_36_p6 c4_B9_sub_36_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) c4_B9_sub_36_p8 c4_B9_sub_36_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) c4_B9_sub_36_p10 c4_B9_sub_36_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) c4_B9_sub_36_p12 c4_B9_sub_36_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) c4_B9_sub_36_p14 c4_B9_sub_36_p15))))

private theorem c4_B9_sub_37_p0 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10318828 17576199) (.lf 12460472 21226728)) (.spT (.lf 10298753 17528756) (.lf 12436230 21172183))) (.lf 16723520 28500844)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p1 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10278658 17470417) (.lf 12411964 21106735)) (.spT (.lf 10205246 17370424) (.lf 12381720 21046248))) (.lf 16690889 28402950)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p2 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10185333 17320223) (.lf 12357561 20988874)) (.spT (.lf 10170406 17265230) (.lf 12339450 20928505))) (.lf 16658321 28288963)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p3 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10150562 17225379) (.lf 12315373 20881505)) (.spT (.lf 10082685 17172282) (.lf 12291273 20821254))) (.lf 16625817 28191451)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p4 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10101017 17081708) (.lf 12255263 20767861)) (.spT (.lf 10043289 17073072) (.lf 12243248 20707786))) (.lf 16577108 28077765)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p5 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10025246 16936937) (.lf 12221252 20660599)) (.spT (.lf 10005779 16884841) (.lf 12197521 20601273))) (.lf 16544763 27980728)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p6 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9986256 16892724) (.lf 12173721 20554351)) (.spT (.lf 9966827 16793176) (.lf 12150037 20495140))) (.lf 16512480 27883880)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p7 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9952227 16751814) (.lf 12132239 20448356)) (.spT (.lf 9914023 16709940) (.lf 12114510 20401080))) (.lf 16480261 27787222)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p8 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9895025 16667921) (.lf 12091295 20351988)) (.spT (.lf 9875717 16616128) (.lf 12067702 20293006))) (.lf 16448679 27700383)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p9 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9837967 16530466) (.lf 12050332 20249123)) (.spT (.lf 9809285 16482754) (.lf 12015200 20190569))) (.lf 16416553 27612036)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p10 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9804117 16449085) (.lf 12008870 20154947)) (.spT (.lf 9784912 16397534) (.lf 11985346 20096137))) (.lf 16400552 27515876)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p11 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9765819 16362704) (.lf 11961960 20054090)) (.spT (.lf 9732895 16296031) (.lf 11950221 20007134))) (.lf 16368551 27435873)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p12 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9713941 16253426) (.lf 11926949 19957302)) (.spT (.lf 9694857 16213838) (.lf 11903517 19910438))) (.lf 16336675 27348142)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p13 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9669048 16150562) (.lf 11886080 19864962)) (.spT (.lf 9650014 16110964) (.lf 11862682 19806468))) (.lf 16312744 27268373)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p14 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9619632 16057214) (.lf 11839547 19780196)) (.spT (.lf 9600658 16017853) (.lf 11816195 19733492))) (.lf 16280930 27180845)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_37_p15 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9582457 15970725) (.lf 11822212 19688256)) (.spT (.lf 9540512 15908376) (.lf 11798894 19641620))) (.lf 16257092 27101387)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_37 :
    evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10318828 17576199) (.lf 12460472 21226728)) (.spT (.lf 10298753 17528756) (.lf 12436230 21172183))) (.lf 16723520 28500844)) (.spT (.spC (.spT (.lf 10278658 17470417) (.lf 12411964 21106735)) (.spT (.lf 10205246 17370424) (.lf 12381720 21046248))) (.lf 16690889 28402950))) (.spC (.spT (.spC (.spT (.lf 10185333 17320223) (.lf 12357561 20988874)) (.spT (.lf 10170406 17265230) (.lf 12339450 20928505))) (.lf 16658321 28288963)) (.spT (.spC (.spT (.lf 10150562 17225379) (.lf 12315373 20881505)) (.spT (.lf 10082685 17172282) (.lf 12291273 20821254))) (.lf 16625817 28191451)))) (.spC (.spC (.spT (.spC (.spT (.lf 10101017 17081708) (.lf 12255263 20767861)) (.spT (.lf 10043289 17073072) (.lf 12243248 20707786))) (.lf 16577108 28077765)) (.spT (.spC (.spT (.lf 10025246 16936937) (.lf 12221252 20660599)) (.spT (.lf 10005779 16884841) (.lf 12197521 20601273))) (.lf 16544763 27980728))) (.spC (.spT (.spC (.spT (.lf 9986256 16892724) (.lf 12173721 20554351)) (.spT (.lf 9966827 16793176) (.lf 12150037 20495140))) (.lf 16512480 27883880)) (.spT (.spC (.spT (.lf 9952227 16751814) (.lf 12132239 20448356)) (.spT (.lf 9914023 16709940) (.lf 12114510 20401080))) (.lf 16480261 27787222))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9895025 16667921) (.lf 12091295 20351988)) (.spT (.lf 9875717 16616128) (.lf 12067702 20293006))) (.lf 16448679 27700383)) (.spT (.spC (.spT (.lf 9837967 16530466) (.lf 12050332 20249123)) (.spT (.lf 9809285 16482754) (.lf 12015200 20190569))) (.lf 16416553 27612036))) (.spC (.spT (.spC (.spT (.lf 9804117 16449085) (.lf 12008870 20154947)) (.spT (.lf 9784912 16397534) (.lf 11985346 20096137))) (.lf 16400552 27515876)) (.spT (.spC (.spT (.lf 9765819 16362704) (.lf 11961960 20054090)) (.spT (.lf 9732895 16296031) (.lf 11950221 20007134))) (.lf 16368551 27435873)))) (.spC (.spC (.spT (.spC (.spT (.lf 9713941 16253426) (.lf 11926949 19957302)) (.spT (.lf 9694857 16213838) (.lf 11903517 19910438))) (.lf 16336675 27348142)) (.spT (.spC (.spT (.lf 9669048 16150562) (.lf 11886080 19864962)) (.spT (.lf 9650014 16110964) (.lf 11862682 19806468))) (.lf 16312744 27268373))) (.spC (.spT (.spC (.spT (.lf 9619632 16057214) (.lf 11839547 19780196)) (.spT (.lf 9600658 16017853) (.lf 11816195 19733492))) (.lf 16280930 27180845)) (.spT (.spC (.spT (.lf 9582457 15970725) (.lf 11822212 19688256)) (.spT (.lf 9540512 15908376) (.lf 11798894 19641620))) (.lf 16257092 27101387)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) c4_B9_sub_37_p0 c4_B9_sub_37_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) c4_B9_sub_37_p2 c4_B9_sub_37_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) c4_B9_sub_37_p4 c4_B9_sub_37_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) c4_B9_sub_37_p6 c4_B9_sub_37_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) c4_B9_sub_37_p8 c4_B9_sub_37_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) c4_B9_sub_37_p10 c4_B9_sub_37_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) c4_B9_sub_37_p12 c4_B9_sub_37_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) c4_B9_sub_37_p14 c4_B9_sub_37_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 13405705 23538195) (.spT (.lf 11415796 19879118) (.lf 13405705 23440009))) (.lf 17509493 30651427)) (.spT (.spC (.spT (.lf 11335703 19755146) (.lf 13372996 23359586)) (.spT (.lf 11255931 19626985) (.lf 13340363 23274740))) (.lf 17458246 30497685))) (.spC (.spT (.spC (.spT (.lf 11223072 19554840) (.lf 13301419 23191947)) (.spT (.lf 11190160 19487492) (.lf 13262412 23113933))) (.lf 17390265 30327591)) (.spT (.spC (.spT (.lf 11157408 19405417) (.lf 13223595 23021244)) (.spT (.lf 11135531 19334721) (.lf 13197667 22943458))) (.lf 17339366 30174896)))) (.spC (.spC (.spT (.spC (.spT (.lf 11097426 19271571) (.lf 13152505 22867959)) (.spT (.lf 11075836 19201802) (.lf 13126916 22791193))) (.lf 17288350 30039211)) (.spT (.spC (.spT (.lf 11048811 19127538) (.lf 13094887 22708171)) (.spT (.lf 10965533 19016866) (.lf 13056635 22638042))) (.lf 17229374 29887559))) (.spC (.spT (.spC (.spT (.lf 10938848 18949628) (.lf 13024861 22561992)) (.spT (.lf 10917483 18880366) (.lf 12999422 22485674))) (.lf 17187445 29736628)) (.spT (.spC (.spT (.lf 10885561 18823171) (.lf 12961412 22417938)) (.spT (.lf 10864279 18754179) (.lf 12936072 22341918))) (.lf 17120438 29602612))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10782435 18641088) (.lf 12898614 22268823)) (.spT (.lf 10800990 18575948) (.lf 12860714 22193024))) (.lf 17070864 29470594)) (.spT (.spC (.spT (.lf 10739085 18515070) (.lf 12846756 22128220)) (.spT (.lf 10707806 18450758) (.lf 12809338 22053384))) (.lf 17029227 29345685))) (.spC (.spT (.spC (.spT (.lf 10686877 18396030) (.lf 12784302 21991615)) (.spT (.lf 10660888 18330158) (.lf 12753212 21916998))) (.lf 16979410 29212838)) (.spT (.spC (.spT (.lf 10640084 18274184) (.lf 12728324 21854026)) (.spT (.lf 10614157 18214675) (.lf 12697310 21785794))) (.lf 16938017 29088659)))) (.spC (.spC (.spT (.spC (.spT (.lf 10593612 18061912) (.lf 12672733 21725123)) (.spT (.lf 10468998 18009002) (.lf 12641808 21663275))) (.lf 16888730 28957260)) (.spT (.spC (.spT (.lf 10445003 17948872) (.lf 12612833 21594769)) (.spT (.lf 10424662 17894566) (.lf 12588271 21533363))) (.lf 16855777 28841923))) (.spC (.spT (.spC (.spT (.lf 10404331 17838735) (.lf 12563720 21470435)) (.spT (.lf 10384050 17778465) (.lf 12539230 21403086))) (.lf 16806507 28727018)) (.spT (.spC (.spT (.lf 10358728 17729593) (.lf 12508652 21345375)) (.spT (.lf 10333425 17671207) (.lf 12478098 21278157))) (.lf 16773714 28612242)))))) = true) ∧
    (evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10318828 17576199) (.lf 12460472 21226728)) (.spT (.lf 10298753 17528756) (.lf 12436230 21172183))) (.lf 16723520 28500844)) (.spT (.spC (.spT (.lf 10278658 17470417) (.lf 12411964 21106735)) (.spT (.lf 10205246 17370424) (.lf 12381720 21046248))) (.lf 16690889 28402950))) (.spC (.spT (.spC (.spT (.lf 10185333 17320223) (.lf 12357561 20988874)) (.spT (.lf 10170406 17265230) (.lf 12339450 20928505))) (.lf 16658321 28288963)) (.spT (.spC (.spT (.lf 10150562 17225379) (.lf 12315373 20881505)) (.spT (.lf 10082685 17172282) (.lf 12291273 20821254))) (.lf 16625817 28191451)))) (.spC (.spC (.spT (.spC (.spT (.lf 10101017 17081708) (.lf 12255263 20767861)) (.spT (.lf 10043289 17073072) (.lf 12243248 20707786))) (.lf 16577108 28077765)) (.spT (.spC (.spT (.lf 10025246 16936937) (.lf 12221252 20660599)) (.spT (.lf 10005779 16884841) (.lf 12197521 20601273))) (.lf 16544763 27980728))) (.spC (.spT (.spC (.spT (.lf 9986256 16892724) (.lf 12173721 20554351)) (.spT (.lf 9966827 16793176) (.lf 12150037 20495140))) (.lf 16512480 27883880)) (.spT (.spC (.spT (.lf 9952227 16751814) (.lf 12132239 20448356)) (.spT (.lf 9914023 16709940) (.lf 12114510 20401080))) (.lf 16480261 27787222))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9895025 16667921) (.lf 12091295 20351988)) (.spT (.lf 9875717 16616128) (.lf 12067702 20293006))) (.lf 16448679 27700383)) (.spT (.spC (.spT (.lf 9837967 16530466) (.lf 12050332 20249123)) (.spT (.lf 9809285 16482754) (.lf 12015200 20190569))) (.lf 16416553 27612036))) (.spC (.spT (.spC (.spT (.lf 9804117 16449085) (.lf 12008870 20154947)) (.spT (.lf 9784912 16397534) (.lf 11985346 20096137))) (.lf 16400552 27515876)) (.spT (.spC (.spT (.lf 9765819 16362704) (.lf 11961960 20054090)) (.spT (.lf 9732895 16296031) (.lf 11950221 20007134))) (.lf 16368551 27435873)))) (.spC (.spC (.spT (.spC (.spT (.lf 9713941 16253426) (.lf 11926949 19957302)) (.spT (.lf 9694857 16213838) (.lf 11903517 19910438))) (.lf 16336675 27348142)) (.spT (.spC (.spT (.lf 9669048 16150562) (.lf 11886080 19864962)) (.spT (.lf 9650014 16110964) (.lf 11862682 19806468))) (.lf 16312744 27268373))) (.spC (.spT (.spC (.spT (.lf 9619632 16057214) (.lf 11839547 19780196)) (.spT (.lf 9600658 16017853) (.lf 11816195 19733492))) (.lf 16280930 27180845)) (.spT (.spC (.spT (.lf 9582457 15970725) (.lf 11822212 19688256)) (.spT (.lf 9540512 15908376) (.lf 11798894 19641620))) (.lf 16257092 27101387)))))) = true) :=
  ⟨c4_B9_sub_36, c4_B9_sub_37⟩
